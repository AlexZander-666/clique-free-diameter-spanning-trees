"""Offline rebuild of the project from source against a prepared dependency set."""
import datetime, json, os, re, resource, shutil, subprocess, sys, time, tomllib
from pathlib import Path as P
SRC = P(__file__).resolve().parent
sys.path.insert(0, str(SRC))
from names import audit, make_queries, require, selected, sha
from tables import rows, tables

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')

def snapshot(src):
    manifest = src/'SHA256SUMS'
    actual = []
    for f in sorted(src.rglob('*'), key=lambda x:x.relative_to(src).as_posix()):
        require(not f.is_symlink() and (f.is_dir() or f.is_file()), f)
        require(f.suffix not in ('.olean','.ilean','.ir','.so','.pyc') and f.name != '.lake', f)
        if f.is_file() and f != manifest:
            actual.append(sha(f)+'  '+f.relative_to(src).as_posix()+'\n')
    require(''.join(actual).encode() == manifest.read_bytes(), 'source manifest')
    return sha(manifest)

def graph(src):
    lean = src/'lean'
    modules = rows(src/'modules.tsv')
    order = [r['module'] for r in modules]
    require(len(set(order)) == len(order) == 182 and order[-1] == 'Joined', 'module list')
    cfg = tomllib.loads((lean/'lakefile.toml').read_text())
    require(cfg['defaultTargets'] == ['Joined'] and cfg['lean_lib'] == [dict(name='Joined',roots=order)], 'Lake targets')
    require({p.relative_to(lean).as_posix() for p in lean.rglob('*.lean')} == {r['source'] for r in modules}, 'tree')
    deps, external = {}, set()
    for idx, row in enumerate(modules,1):
        m = row['module']
        require(int(row['index']) == idx and re.fullmatch(r'\w+(?:\.\w+)*',m), m)
        require(row['source'] == m.replace('.','/')+'.lean', m)
        path = lean/row['source']
        require(sha(path) == row['sha256'], path)
        imports = re.findall(r'^import ([\w.]+)$',path.read_text(),re.M)
        local = [x for x in imports if x in order]
        require(local == row['local_dependencies'].split() and all(x in deps for x in local), m)
        deps[m] = local
        external.update(set(imports)-set(local))
    seen = {'Joined'}
    for m in reversed(order):
        if m in seen:
            seen.update(deps[m])
    require(seen == set(order), 'Joined closure')
    lock = json.loads((src/'dependencies.json').read_text())
    require(external == set(lock['reference']['direct_objects']), 'external imports')
    mf = lean/'lake-manifest.json'
    require(sha(mf) == lock['manifest'] and (lean/'lean-toolchain').read_text().strip() == lock['toolchain'], 'pins')
    pins = json.loads(mf.read_bytes())
    pkgs = lock['packages']
    require(len(pkgs) == len(pins['packages']) == 9 and cfg['name'] == pins['name'], 'package list')
    require({x['name']:x['rev'] for x in pins['packages']} == {k:v['rev'] for k,v in pkgs.items()}, 'versions')
    require(cfg['require'] == [dict(name='mathlib',scope='leanprover-community',
            git='https://github.com/leanprover-community/mathlib4', rev=pkgs['mathlib']['rev'])], 'Mathlib pin')
    selected(src)
    return modules, lock

def read(*args):
    return subprocess.check_output(args, text=True, stderr=subprocess.STDOUT).strip()

def no_shadows(paths, order):
    roots = {m.split('.')[0] for m in order}
    for path in paths:
        for m in roots:
            for suffix in ('','.olean','.olean.server','.olean.private','.ir','.so','.ilean'):
                f = path/(m+suffix)
                require(not f.exists() and not f.is_symlink(), ('project name in dependency path', f))

def environment(pkg, lock, order):
    ref = lock['reference']
    ver = read('lean','--version')
    require('version 4.33.1,' in ver and 'commit '+lock['lean_commit']+',' in ver, ver)
    prefix = P(read('lean','--print-prefix')).resolve()
    tools = {}
    for name in ('lean','leanchecker','lake'):
        tool = P(shutil.which(name)).resolve()
        require(tool == prefix/'bin'/name, tool)
        tools[name] = sha(tool)
    libs = []
    packages = {}
    for name, spec in sorted(lock['packages'].items()):
        path = pkg/name
        require(path.resolve() == path and path.is_dir(), path)
        git = ['git','--no-optional-locks','-C',path]
        require(P(read(*git,'rev-parse','--show-toplevel')).resolve() == path, path)
        require(read(*git,'rev-parse','HEAD') == spec['rev'], name)
        require(not read(*git,'diff','--no-ext-diff','--name-only','HEAD','--'), ('tracked changes',name))
        require(sha(path/'LICENSE') == spec['license_sha256'], ('license',name))
        packages[name] = spec['rev']
        lib = path/'.lake/build/lib/lean'
        if lib.is_dir():
            require(lib.resolve() == lib, lib)
            libs.append(lib)
    inherited = json.loads((pkg/'mathlib/lake-manifest.json').read_bytes())
    require(all(packages[p['name']] == p['rev'] for p in inherited['packages']), 'inherited lock')
    stdlib = prefix/'lib/lean'
    no_shadows(libs+[stdlib], order)
    obj = {}
    for m in ref['direct_objects']:
        rel = m.replace('.','/')+'.olean'
        found = [p/rel for p in libs+[stdlib] if (p/rel).is_file()]
        require(found == [pkg/'mathlib/.lake/build/lib/lean'/rel], ('import',m,found))
        obj[m] = sha(found[0])
    actual = dict(version=ver, tools=tools, direct_objects=obj)
    if ver == ref['version']:
        require(actual == ref, 'reference tool or direct object mismatch')
    return libs, dict(packages=packages, actual=actual, reference_match=(actual == ref))

def run(work, tag, *cmd):
    log = work/(tag+'.log')
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open('xb') as f:
        ret = subprocess.run(cmd, cwd=work, stdout=f, stderr=subprocess.STDOUT)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    record = dict(tag=tag, command=list(map(str,cmd)), end=utc(), exit=ret.returncode,
        seconds=round(time.monotonic()-start,4), cpu=round(after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,4),
        peak_kib=after.ru_maxrss, log=sha(log))
    with (work/'commands.jsonl').open('a') as f:
        print(json.dumps(record), file=f)
    print(tag, ret.returncode, record['seconds'], flush=True)
    ret.check_returncode()
    text = log.read_text()
    require(not re.search(r'error:|warning:|sorryAx|\bpanic\b|\?m\.\d+',text), tag)
    return text

LEAN = ['lean','-j1','-DwarningAsError=true']

def compile_one(src, work, obj, row):
    m = row['module']
    path = work/row['source']
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), path)
    shutil.copyfile(src/'lean'/row['source'], path)
    require(sha(path) == row['sha256'], m)
    target = obj/path.relative_to(work).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    require(not target.exists() and not target.is_symlink(), target)
    run(work,'compile.'+m,*LEAN,'-o',target,row['source'])
    require(target.is_file() and not target.is_symlink(), target)
    return sha(target)

def replay_one(work, m):
    fresh = m == 'Count25'
    args = ['--fresh'] if fresh else []
    text = run(work,'replay.'+m,'leanchecker','-v',*args,m)
    expected = 'replaying '+m+(' with --fresh' if fresh else '')
    require(text.splitlines() == [expected], ('replay',m,text[:200]))

def queries(src, work, order):
    make_queries(src, work, order)
    shutil.copyfile(src/'targets.lean',work/'targets.lean')
    run(work,'targets',*LEAN,'targets.lean')
    require(sha(work/'targets.log') == sha(src/'targets.txt'), 'Publication signatures')
    run(work,'inventory',*LEAN,'Inventory.lean')
    run(work,'types',*LEAN,'Types.lean')
    info = audit(src, work, order)
    for file in ['declarations.jsonl','coverage.tsv']:
        require(sha(work/file) == sha(src/file), file)
    return info

def main(out, pkg):
    start = utc()
    require(not any(k in os.environ for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT')), 'inherited paths')
    require(set(out.iterdir()) == {out/n for n in ('tmp','cache','home')}, 'output not new')
    require(not any((out/'cache').iterdir()), 'nonempty cache')
    sid = snapshot(SRC)
    modules, lock = graph(SRC)
    order = [r['module'] for r in modules]
    cells = tables(SRC)
    libs, meta = environment(pkg, lock, order)
    write(out/'environment.json',meta)
    work, obj = out/'work', out/'objects'
    work.mkdir()
    obj.mkdir()
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str,[obj]+libs))
    objects = {}
    for row in modules:
        objects[row['source'][:-5]+'.olean'] = compile_one(SRC,work,obj,row)
    for m in order:
        replay_one(work,m)
    counts = queries(SRC,work,order)
    require(objects == {p.relative_to(obj).as_posix():sha(p) for p in obj.rglob('*.olean')}, 'object set')
    require(all(sha(work/r['source']) == r['sha256'] for r in modules), 'staged sources')
    require(snapshot(SRC) == sid and environment(pkg,lock,order) == (libs,meta), 'inputs changed')
    write(out/'objects.json', objects)
    evidence = {str(p.relative_to(out)):sha(p) for p in [out/'environment.json',out/'objects.json',
        work/'commands.jsonl',work/'targets.log',work/'inventory.jsonl',work/'types.log',work/'declarations.jsonl',work/'coverage.tsv']}
    write(out/'run.json',dict(start=start, end=utc(), source_manifest=sid, compiled=len(objects),
          replayed=len(order), names=counts, tables=cells, reference_match=meta['reference_match'], evidence=evidence))

if __name__ == '__main__':
    main(*(P(x).resolve(strict=True) for x in sys.argv[1:]))
