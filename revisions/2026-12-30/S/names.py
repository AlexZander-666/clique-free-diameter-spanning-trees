"""Read the named subset and account separately for all imported module entries."""
import hashlib, json, re
from pathlib import Path as P
from collections import Counter

def require(ok, what):
    if not ok:
        raise ValueError(str(what))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def selected(src):
    names = (src/'selected.txt').read_text().splitlines()
    require(len(names) == 2960 and names == sorted(set(names)), 'selection')
    require(all(re.fullmatch(r'[A-Za-z][A-Za-z_0-9.]*', n) for n in names), 'names')
    return names

def make_queries(src, work, order):
    names = selected(src)
    (work/'order.txt').write_text(''.join(m+'\n' for m in order))
    (work/'selected.txt').write_bytes((src/'selected.txt').read_bytes())
    (work/'Inventory.lean').write_bytes((src/'Inventory.lean').read_bytes())
    lines = ['import Joined', 'set_option pp.fullNames true']
    for n in names:
        if n.startswith('Count25.'):
            lines.append('set_option pp.proofs true in')
        lines.extend(['#check @'+n, '#print axioms '+n])
    (work/'Types.lean').write_text('\n'.join(lines)+'\n')

def read_types(text, names):
    pattern = r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])\n"
    matches = list(re.finditer(pattern, text, re.M))
    require([m[1] for m in matches] == names, 'missing, extra or unordered axiom record')
    parsed = {}
    pos = 0
    for m in matches:
        name = m[1]
        typ = text[pos:m.start()].strip().removeprefix('@')
        pos = m.end()
        require(typ.startswith(name+' : ') and not re.search(r'\n@?[\w.]+ : ',typ), name)
        ax = sorted(x.strip() for x in (m[2] or '').split(',') if x.strip())
        require(set(ax) <= {'propext','Classical.choice','Quot.sound'}, name)
        parsed[name] = (typ[len(name)+3:], ax)
    require(pos == len(text), 'trailing bytes')
    return parsed

def audit(src, work, order):
    names = selected(src)
    types = read_types((work/'types.log').read_text(), names)
    counts, records = {}, {}
    for line in (work/'inventory.jsonl').read_text().splitlines():
        d = json.loads(line)
        mod = d['module']
        if 'constants' in d:
            require(mod in order and mod not in counts, mod)
            counts[mod] = d['constants']
            continue
        n = d['name']
        require(mod in counts and n in types and n not in records, n)
        typ, ax = types[n]
        require(sorted(d['axioms']) == ax and d['expr'], n)
        records[n] = dict(name=n, module=mod, type=typ, axioms=ax,
            expression_sha256=hashlib.sha256(d['expr'].encode()).hexdigest())
    require(sorted(records) == names and set(counts) == set(order), 'inventory coverage')
    selected_counts = Counter(d['module'] for d in records.values())
    require(all(0 <= selected_counts[m] <= counts[m] for m in order), 'module subtotal')
    data = ''.join(json.dumps(records[n], ensure_ascii=False)+'\n' for n in names)
    (work/'declarations.jsonl').write_text(data)
    (work/'coverage.tsv').write_text('module\tmodule_entries\tselected\tunlisted\n'+''.join(
        f'{m}\t{counts[m]}\t{selected_counts[m]}\t{counts[m]-selected_counts[m]}\n' for m in order))
    return dict(modules=len(order), entries=sum(counts.values()), selected=len(names),
                axioms=dict(Counter(a for _, ax in types.values() for a in ax)))
