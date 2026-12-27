"""Isolated failure controls for the transcript checker. Each change must be rejected."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit import check,need,digest,ROOT

a=(ROOT/'validation/types.txt').read_bytes()
check(a,a)
one=b'Count25.question25 :'
two=b'Count25.question25_three :'
start=a.index(one); split=a.index(two); end=a.index(b'END-TYPES')
u=a[start:split];v=a[split:end]
def replace_once(x,y):
    need(x in a,x);return a.replace(x,y,1)
mutations={
 'omission':a[:start]+a[split:],
 'duplicate':a[:start]+u+a[start:],
 'reorder':a[:start]+v+u+a[end:],
 'truncated':a[:-450],
 'bad_axiom':replace_once(b'[propext, Classical.choice, Quot.sound]',b'[propext, injectedAssumption, Quot.sound]'),
 'changed_value':replace_once(b'Solution 3 3 5 3 864',b'Solution 3 3 5 3 863'),
 'weaker_input':replace_once(b'Count25.question25 : \xe2\x88\x80 (w d r : \xe2\x84\x95), 3',b'Count25.question25 : \xe2\x88\x80 (w d r : \xe2\x84\x95), 4'),
 'changed_definition':replace_once(b'Nat.card V = d + 1 + w',b'Nat.card V = d + 2 + w'),
 'auxiliary_type':replace_once(b'Count25.Layered.dist :',b'Count25.Layered.dist : True '+bytes.fromhex('e28692')+b' '),
}
for key,raw in mutations.items():
    try:check(raw,a)
    except ValueError as ex:print('REJECT',key,digest(raw),str(ex)[:140])
    else:raise RuntimeError('accepted modified receipt: '+key)
need(check(a,a)['declarations']==1236,'positive repeat')
print('ACCEPT reference again',digest(a))
