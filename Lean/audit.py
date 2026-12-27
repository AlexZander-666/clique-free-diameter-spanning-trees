"""List the local proof closure, generate a typed kernel audit, and validate the whole receipt."""
import hashlib,json,re,sys,collections
from pathlib import Path

ROOT=Path(__file__).resolve().parent
def need(ok,what):
    if not ok:raise ValueError(str(what))
def digest(data):return hashlib.sha256(data).hexdigest()
def path(m):return ROOT/(m.replace('.','/')+'.lean')
def closure():
    found={};pending=set()
    def visit(m):
        if m in found:return
        need(m not in pending,'cycle '+m);pending.add(m)
        src=path(m).read_text()
        for parent in re.findall(r'^import (Count25[.\w]*)$',src,re.M):visit(parent)
        pending.remove(m);found[m]=src
    visit('Count25')
    have=set((ROOT/'Count25').rglob('*.lean'))|{ROOT/'Count25.lean'}
    need(set(map(path,found))==have,'unlisted module or missing import')
    return found
def declarations(mods):
    names={}
    for m,s in mods.items():
        stack=[]
        for no,line in enumerate(s.splitlines(),1):
            if line.startswith('namespace '):stack.append(line.split()[1])
            if line.startswith('end '):need(stack.pop()==line.split()[1],(m,no,line))
            a=re.match(r'^(?:noncomputable )?(abbrev|def|theorem|structure) ([\w.]+)',line)
            if not a:continue
            kind,name=a.groups()
            name='.'.join(stack+[name])
            need(name.startswith('Count25.') and name not in names,(m,no,name))
            names[name]=(kind,m,no)
        need(not stack,(m,stack))
        need(not re.search(r'\b(?:s[o]rry|ad[m]it|ax[i]om|native_dec[i]de|un[s]afe|ex[t]ern|impl[e]mented_by|opaque|partial|unsafeCast)\b',s),m)
    return names
def write(out):
    mods=closure();names=declarations(mods)
    rows=['import Count25','set_option pp.fullNames true','set_option pp.proofs true',
          '#eval IO.println "BEGIN-TYPES"']
    for n in names:rows.extend(['#check @'+n,'#print axioms '+n])
    rows+=['#eval IO.println "END-TYPES"','#eval IO.println "BEGIN-DEFINITIONS"']
    for n,(k,m,v) in names.items():
        if k!='theorem':rows+=['#print '+n]
    rows+=['#eval IO.println "END-DEFINITIONS"']
    out.mkdir(parents=True,exist_ok=True)
    (out/'Audit.lean').write_text('\n'.join(rows)+'\n')
    (out/'modules.txt').write_text(''.join(m+'\n' for m in mods))
    (out/'declarations.tsv').write_text(''.join(f'{n}\t{k}\t{m}\t{v}\n' for n,(k,m,v) in names.items()))
    print('modules',len(mods),'declarations',len(names),dict(collections.Counter(t[0] for t in names.values())))
def check(raw,expected=None):
    names=declarations(closure());s=raw.decode()
    need(s.startswith('BEGIN-TYPES\n') and s.endswith('END-DEFINITIONS\n'),'receipt boundaries')
    marker='END-TYPES\nBEGIN-DEFINITIONS\n'
    need(s.count(marker)==1,'section order')
    a,b=s.removeprefix('BEGIN-TYPES\n').split(marker)
    need(len(b)>10000 and 'Count25.ExactRule' in b,'definition section')
    need(not re.search(r'error:|warning:|sorryAx|\bpanic\b|\?m\.\d+',s),'diagnostic/placeholder')
    pats=list(re.finditer(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])\n",a,re.M))
    need(len(pats)==len(names),('axiom records',len(pats),len(names)))
    pos=0;uses=collections.Counter()
    for name,match in zip(names,pats):
        need(match[1]==name,(name,match[1]))
        typ=a[pos:match.start()].strip().lstrip('@')
        need(typ.startswith(name+' :') and len(typ)>len(name)+3,(name,typ[:120]))
        need(not re.search(r'^@?Count25\.',typ[len(name):],re.M),'extra type '+name)
        axioms=set(x.strip() for x in (match[2] or '').split(',') if x.strip())
        need(axioms<={'propext','Classical.choice','Quot.sound'},(name,sorted(axioms)))
        uses.update(axioms);pos=match.end()
    need(pos==len(a),'unparsed type tail')
    if expected is not None:need(raw==expected,'type or definition bytes differ')
    return dict(declarations=len(names),axioms=dict(uses),sha256=digest(raw))
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='write':write(Path(sys.argv[2]))
    elif mode=='check':
        raw=Path(sys.argv[2]).read_bytes()
        print(json.dumps(check(raw,Path(sys.argv[3]).read_bytes() if len(sys.argv)>3 else None),sort_keys=True))
    else:raise SystemExit('write OUT | check LOG [BASELINE]')
