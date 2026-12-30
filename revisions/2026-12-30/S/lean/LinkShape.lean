import G32Visit
import StepsRun
import StepsRank
open Count25 G32.Cost G32Address
namespace Link32

def gap (b : Bool) : List ℕ := if b then [0] else []

def flat : Bool → Runs → List ℕ
  | b, [] => gap b
  | b, (L,c)::R => gap b ++ (L ++ flat c R)

variable {w : ℕ}
def tailOf (a : Address w) := flat (first a) (shape a)

theorem flat_sum (b : Bool) (R : Runs) : (flat b R).sum = units R := by
  induction R generalizing b with
  | nil => cases b <;> rfl
  | cons p R ih =>
    rcases p with ⟨L,c⟩
    rw [flat,List.sum_append,List.sum_append,ih,show (gap b).sum = 0 by cases b <;> rfl,zero_add]
    rfl

theorem flat_bound (b : Bool) (R : Runs) (h : SmallRuns R) :
    (flat b R).length ≤ 3*units R+1 ∧ R.length ≤ units R := by
  induction R generalizing b with
  | nil => cases b <;> exact ⟨by decide,le_rfl⟩
  | cons p R ih =>
    rcases p with ⟨L,c⟩
    have a : 0 < L.sum ∧ L.length ≤ L.sum+1 := h _ (List.mem_cons_self ..)
    obtain ⟨u,v⟩ := ih c fun _ m => h _ (List.mem_cons_of_mem _ m)
    have g : (gap b).length ≤ 1 := by cases b <;> decide
    rw [flat,List.length_append,List.length_append,List.length_cons,
      show units ((L,c)::R) = L.sum + units R from rfl]
    omega

theorem limits (a : Address w) :
    (tailOf a).sum = w ∧ (tailOf a).length ≤ 3*w+1 ∧ (shape a).length ≤ w := by
  have h := flat_bound (first a) _ (shape_small a)
  rw [shape_units] at h
  exact ⟨(flat_sum _ _).trans (shape_units a),h⟩

theorem visits_once (w : ℕ) :
    (schedule w).Nodup ∧
    (schedule w).length = (if w = 0 then 1 else 6 * 4^(w-1) * 2^edgeCap w) ∧
    ∀ a, a ∈ schedule w ↔ (w = 0 → a = pathAddr w) := by
  refine ⟨(schedule_once w).1,by simpa only [run,List.length_map] using (run_spec w).2.1,?_⟩
  intro a
  rw [← List.mem_toFinset,(schedule_once w).2,← Finset.mem_toList]
  exact (visits w).2.1 a

theorem zero : schedule 0 = [pathAddr 0] ∧ tailOf (pathAddr 0) = [0] ∧
    List.ofFn (pathAddr 0).2 = [1] := ⟨rfl,rfl,rfl⟩

def replace (a : Address w) (B : Steps32.Bits w) : Address w := (a.1,B)

theorem replace_ok {a : Address w} (ha : a ∈ schedule w)
    (B : Steps32.Bits w) (h : w = 0 → B = a.2) :
    replace a B ∈ schedule w ∧ tailOf (replace a B) = tailOf a := by
  refine ⟨(visits_once w).2.2 _ |>.mpr fun z => ?_,rfl⟩
  rw [h z]
  exact ((visits_once w).2.2 _).mp ha z

def probe : Address 2 := (((0,1),fun _ => 0),fun i => if i.val = 5 then 0 else 1)

theorem order_control :
    tailOf probe = [2,0] ∧
    (edges 0 0 [2,0])[5]? = some ((1,1),(1,2)) ∧
    (edges 0 0 [2,0])[6]? = some ((1,0),(2,0)) ∧
    Steps32.pos (Steps32.levels 4 [2,0]).val 1 4 = 5 ∧
    Steps32.pos (Steps32.levels 4 [2,0]).val 2 3 = 6 := by
  exact ⟨rfl,rfl,rfl,by decide,by decide⟩

end Link32
