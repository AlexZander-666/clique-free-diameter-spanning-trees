"""Rebuild the proof and check the separate publication declarations."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys
root = Path(__file__).resolve().parent
src = root / 'Lean'
sys.path.insert(0, str(src))
import cold

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def verify(cache, out, guard=None):
    cache, out = Path(cache).resolve(), Path(out).resolve()
    if guard:
        guard()
    subprocess.run(['sha256sum', '--quiet', '-c', 'SOURCE.sha256'], cwd=root, check=True)
    cold.main(out, cache, 'all', guard)
    cold.main(out, cache, 'fresh', guard)
    e = json.loads((out / 'all/environment.json').read_bytes())
    obj = out / 'objects'
    env = dict(os.environ, LEAN_NUM_THREADS='1', TMPDIR=str(out/'tmp'),
               LEAN_PATH=os.pathsep.join([str(obj)] + e['compiled_search_paths']),
               LEAN_SRC_PATH=str(cache / 'mathlib'))
    def run(tag, *cmd):
        if guard:
            guard()
        res = subprocess.run(cmd, cwd=src, env=env, capture_output=True)
        (out / (tag+'.stdout')).write_bytes(res.stdout)
        (out / (tag+'.stderr')).write_bytes(res.stderr)
        print(tag, json.dumps(cmd), res.returncode, hashlib.sha256(res.stdout).hexdigest(), flush=True)
        check(res.returncode == 0 and not res.stderr, tag)
        return res.stdout.decode()
    check(run('umbrella', 'leanchecker','-v','--fresh','Count25').strip() ==
          'replaying Count25 with --fresh', 'root replay')
    run('compile', 'lean', '-j1', '-DwarningAsError=true', '-o', str(obj/'Publication.olean'), 'Publication.lean')
    check(run('publication', 'leanchecker','-v','Publication').strip() == 'replaying Publication', 'publication replay')
    types = run('targets', 'lean', '-j1', '-DwarningAsError=true', '../targets.lean')
    check(types.encode() == (root/'targets.txt').read_bytes(), 'publication declaration audit')
    names = ['General','Three','Classification','Compare','general','three','classification','compare']
    pairs = re.findall(r"'Publication\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", types)
    check([n for n,a in pairs] == names, 'target order')
    for n,a in pairs:
        check({s.strip() for s in a.split(',')} <= {'propext','Classical.choice','Quot.sound'}, n)
    subprocess.run(['sha256sum','--quiet','-c','SOURCE.sha256'], cwd=root, check=True)
    if guard:
        guard()
    print('Verified Count25 and Publication', flush=True)

if __name__ == '__main__':
    verify(*sys.argv[1:])
