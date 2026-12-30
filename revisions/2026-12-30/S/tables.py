"""Check the two tables against the three certificate families and the local tree counts."""
import ast, csv, re
from names import require, selected

def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter='\t'))

def located(lean, location):
    path, line = location.rsplit(':', 1)
    require(int(line) > 0, location)
    return (lean/path).read_text().splitlines()[int(line)-1]

def edges(text):
    result = ast.literal_eval(text)
    require(len(result) == len(set(result)), 'repeated edge')
    return sorted(result)

def one(pattern, text):
    result, = re.findall(pattern, text, re.M)
    return result

def tables(src):
    lean = src/'lean'
    names = set(selected(src))
    cells, graphs = rows(src/'cells.tsv'), rows(src/'graphs.tsv')
    require(len(cells) == 36 and len(graphs) == 260, 'table size')
    keys = set()
    labels = (lean/'Labels32.lean').read_text()
    for row in cells:
        w, r, b, c, t = (row[k] for k in ('widths','r_min','b','c','t'))
        key = w+'_'+r
        require(key not in keys, key)
        keys.add(key)
        suffix = row['bridge'].removeprefix('Bridge.Freq.cell')
        values = ' '.join([b,c,t])
        require(row['exact'] == 'G32Cover.exact_'+key and row['trees'] == 'Trees32.check_'+key, key)
        require(suffix.split('_')[0] == w and int(suffix.split('_')[1]) <= int(r), suffix)
        for kind, prefix, limit, tail in [
            ('exact', 'ExactCell', r, 'rows_'+key+' '+values),
            ('bridge', 'Cell', suffix.split('_')[1], values+' cats'+suffix),
            ('trees', 'cell', None, 'rows_'+key+' '+values)]:
            full = row[kind]
            line = located(lean, row[kind+'_source'])
            head = 'theorem '+full.split('.')[-1]
            end = tail+' win_'+suffix+' :='
            require(full in names and line.startswith(head+' ') and line.endswith(' '+end), full)
            body = line[len(head):-len(end)]
            if limit is None:
                require(body == f' : cell l{w} ', line)
            else:
                bound = f' (hr : {limit} ≤ r) : {prefix} l{w} r '
                fixed = body == f' : {prefix} l{w} {limit} '
                require((fixed and limit == r) or body in (' (r : ℕ)'+bound, ' {r : ℕ}'+bound), line)
                if int(r) == (6 if sum(map(int,w))-len(w) == 3 else 5):
                    require(not fixed, line)
        block = labels.split('def rows_'+key+' :',1)[1].split('theorem check_'+key+' :',1)[0]
        tab = (lean/('Table'+w+'.lean')).read_text()
        block2 = tab.split('def cats'+suffix+' :',1)[1].split('theorem quality'+suffix,1)[0]
        a = re.findall(r'\((\[[^\]]*\]),(g\d+),(\d+)\)', block)
        z = re.findall(r'\((g\d+),(\[[^\]]*\])\)', block2)
        scores = {g:(edges(d),v) for d,g,v in a}
        gset = [g for g in graphs if g['cell'] == key]
        require(len(gset) == int(c) == len(scores) == len(a) == len(z), key)
        require({g:edges(d) for g,d in z} == {g:x[0] for g,x in scores.items()}, key)
        require({g['graph'] for g in gset} == set(scores) and gset[-1]['source'] == row['last_graph_lean_source'], key)
        require(max(int(x[1]) for x in scores.values()) == int(b), key)
        winners = sorted(g for g,(_,v) in scores.items() if v == b)
        width = (lean/'Count25/Local'/('B'+w+'.lean')).read_text()
        win = one(r'^def win_'+suffix+r' .*? := \[(.*)\]',width)
        require(winners == sorted(win.split(',')) == sorted(row['winners'].split(',')) and len(winners) == int(t), key)
        levels = [j for j,n in enumerate(w) for _ in range(int(n))]
        band = {(i,j) for i,h in enumerate(levels) for j in range(i+1,len(levels)) if levels[j] <= h+1}
        require(ast.literal_eval(one(r'^def l'+w+r' .*?\((\[.*?\]) : List',width)) == levels, key)
        require(edges(one(r'^def full'+w+r' .*? :=\s*(\[.*\])',width)) == sorted(band), key)
        for g in gset:
            name = g['graph']
            deleted, v = scores[name]
            label = ','.join(f'{i}{j}' for i,j in deleted) or 'none'
            require(g['deletions'] == label and g['tau'] == v and g['winner'] == str(v == b), name)
            ref, loc = g['source'].split('@')
            require(ref == name+'_count' and 'Count25.Local.'+ref in names, ref)
            require(located(lean,loc) == f'theorem {ref} : tau (graph {name}) = {v} :=', loc)
            source = (lean/loc.split(':')[0]).read_text()
            actual = edges(one(r'^def '+name+r' .*? :=\s*(\[.*\])', source))
            require(set(deleted) <= band and actual == sorted(band-set(deleted)), ref)
    require({g['cell'] for g in graphs} == keys, 'orphan graph')
    require({g['graph'] for g in graphs} == {f'g{i:03}' for i in range(256)}, 'graph coverage')
    require(len({r['widths'] for r in cells}) == 14 and len({r['bridge'] for r in cells}) == 32, 'thresholds')
    return dict(cells=len(keys), graph_references=len(graphs), distinct_graphs=256)
