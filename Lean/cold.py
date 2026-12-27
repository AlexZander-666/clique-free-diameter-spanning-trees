"""Offline single-threaded rebuild, type check and targeted kernel replay of the frozen proof."""
import argparse,datetime,hashlib,json,os,platform,resource,shutil,subprocess,sys,time,tomllib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit import ROOT,check,digest,need,write,closure,path

def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def item(*cmd):
    return subprocess.check_output(cmd,stderr=subprocess.STDOUT,env=env,cwd=ROOT,text=True).strip()
def git(repo,*cmd):
    return item('git','--no-optional-locks','-C',str(repo),*cmd)
def metadata(cache):
    lock=json.loads((ROOT/'lake-manifest.json').read_bytes())
    spec=tomllib.loads((ROOT/'lakefile.toml').read_text())
    lean=item('lean','--version')
    need('4.33.1,' in lean and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean,lean)
    pin=spec['require'][0]['rev'];need((ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1','toolchain')
    packages={}; search=[]
    for p in sorted(lock['packages'],key=lambda e:e['name']):
        key=p['name']; folder=cache/key; lib=folder/'.lake/build/lib/lean'
        need(key not in packages and folder.is_dir(),('package',key,str(lib)))
        rev=git(folder,'rev-parse','HEAD');need(rev==p['rev'],(key,rev,p['rev']))
        need(not git(folder,'diff','--no-ext-diff','--name-only','HEAD','--'),('dirty tracked files',key))
        packages[key]=rev
        if lib.is_dir():search.append(str(lib))
    need(len(packages)==9 and packages['mathlib']==pin,'manifest')
    original=json.loads((cache/'mathlib/lake-manifest.json').read_bytes())
    need(all(packages[p['name']]==p['rev'] for p in original['packages']),'inherited dependency lock')
    info=dict(utc=utc(),platform=platform.platform(),machine=platform.machine(),python=sys.version,
      lean=lean,lake=item('lake','--version'),cache=str(cache),dependencies=packages,compiled_search_paths=search,
      project_source={str(path(m).relative_to(ROOT)):digest(path(m).read_bytes()) for m in closure()},
      programs={t:digest(Path(shutil.which(t)).read_bytes()) for t in ['lean','leanchecker','lake']},
      scope='project sources rebuilt; dependency commits and tracked trees checked, cached dependency objects')
    return search,info
def main(out,cache,mode='all',guard=None):
    global env
    os.nice(8)
    t=time.monotonic();out=Path(out).resolve();cache=Path(cache).resolve()
    need(mode in ('all','build','replay','fresh'),mode)
    if mode in ('all','build'):out.mkdir(parents=True,exist_ok=False)
    else:need((out/'BUILD_OK').is_file(),'cold build not complete')
    rec=out/mode;rec.mkdir(exist_ok=False)
    obj=out/'objects';obj.mkdir(exist_ok=True)
    tmp=out/'tmp';tmp.mkdir(exist_ok=True)
    env=dict(os.environ,LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',
        MKL_NUM_THREADS='1',TMPDIR=str(tmp),PYTHONDONTWRITEBYTECODE='1')
    env.pop('LEAN_PATH',None)
    if guard:guard()
    libs,info=metadata(cache)
    (rec/'environment.json').write_text(json.dumps(info,sort_keys=True,indent=2)+'\n')
    env['LEAN_PATH']=os.pathsep.join([str(obj)]+libs)
    env['LEAN_SRC_PATH']=str(cache/'mathlib')
    def run(name,*cmd,expect=0):
        if guard:guard()
        before=resource.getrusage(resource.RUSAGE_CHILDREN);s=time.monotonic()
        started=utc();p=subprocess.run(cmd,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        dt=time.monotonic()-s
        (rec/(name+'.stdout')).write_bytes(p.stdout);(rec/(name+'.stderr')).write_bytes(p.stderr)
        d=dict(name=name,start=started,finish=utc(),command=cmd,exit=p.returncode,expected=expect,
          seconds=round(dt,4),user=round(after.ru_utime-before.ru_utime,4),system=round(after.ru_stime-before.ru_stime,4),
          cumulative_maxrss_kib=after.ru_maxrss,stdout_sha256=digest(p.stdout),stderr_sha256=digest(p.stderr))
        with open(rec/'commands.jsonl','a') as f:print(json.dumps(d,sort_keys=True),file=f)
        print(started,name,p.returncode,'%.2f'%dt,flush=True)
        if p.returncode!=expect:print((p.stdout+p.stderr)[:1800].decode(errors='replace'));raise SystemExit(1)
        if expect==0:need(not p.stderr and not any(z in p.stdout for z in (b'warning:',b'error:',b'sorryAx')),name)
        return p.stdout
    mods=list(closure())
    if mode in ('all','build'):
        write(rec)
        for nm in ['modules.txt','declarations.tsv']:
            need((rec/nm).read_bytes()==(ROOT/'validation'/nm).read_bytes(),nm)
        for m in mods:
            dest=obj/(m.replace('.','/')+'.olean');dest.parent.mkdir(exist_ok=True,parents=True)
            need(not dest.exists(),str(dest))
            run('compile.'+m,'lean','-j1','-o',str(dest),str(path(m).relative_to(ROOT)))
            need(dest.exists(),str(dest))
        run('contract','lean','-j1','validation/Contract.lean')
        raw=run('audit','lean','-j1',str(rec/'Audit.lean'))
        report=check(raw,(ROOT/'validation/types.txt').read_bytes())
        (rec/'axioms.json').write_text(json.dumps(report,sort_keys=True)+'\n')
        bad=run('negative',sys.executable,'-IB','negative.py')
        need(bad==(ROOT/'validation/negative.log').read_bytes(),'altered-output control')
        control=(ROOT/'validation/Contract.lean').read_text().replace('Solution 3 3 5 3 864','Solution 3 3 5 3 863')
        (rec/'WrongValue.lean').write_text(control)
        err=run('constant','lean','-j1',str(rec/'WrongValue.lean'),expect=1)
        need(b'863' in err and b'864' in err and b'error:' in err,'constant mutation')
        full=(ROOT/'Count25/Local/B1231.lean').read_text()
        drop=full.replace('[g242,g243,g244,g251]','[g242,g243,g244]').replace(
             'g244_count, g251_count, trivial','g244_count, trivial')
        (rec/'Omit.lean').write_text(drop)
        err=run('omission','lean','-j1',str(rec/'Omit.lean'),expect=1)
        need('g251 ∈ win_1231_5'.encode() in err and b'error:' in err,'omission mutation')
        run('contract.again','lean','-j1','validation/Contract.lean')
        (out/'BUILD_OK').write_text(utc()+'\n')
    if mode in ('all','replay','fresh'):
        expected=json.loads((out/('build' if (out/'build').is_dir() else 'all')/'environment.json').read_bytes())
        for key in ['project_source','dependencies','lean','programs']:need(expected[key]==info[key],key)
        if mode=='fresh':
            raw=run('fresh','leanchecker','-v','--fresh','Count25.Answer')
            need(raw.strip()==b'replaying Count25.Answer with --fresh','replay target')
        else:
            for m in mods:
                if m=='Count25':continue  # umbrella contains only an import
                raw=run('replay.'+m,'leanchecker','-v',m)
                need(raw.strip()==('replaying '+m).encode(),'replay target '+m)
        (rec/'REPLAY_OK').write_text(utc()+'\n')
    if guard:guard()
    elapsed=round(time.monotonic()-t,3)
    (rec/'COMPLETE').write_text(utc()+' wall='+str(elapsed)+'\n')
    print('OK',mode,elapsed,flush=True)
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('out');pa.add_argument('cache')
    pa.add_argument('mode',nargs='?',default='all',choices=['build','replay','all','fresh'])
    a=pa.parse_args();main(a.out,a.cache,a.mode)
