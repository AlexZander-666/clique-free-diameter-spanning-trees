import StepsRun
import StepsRank
namespace Steps32.Controls
open Trees32

def allBits (w : ℕ) : Bits w := fun _ => 1

/-- An invertible matrix with the first diagonal entry zero. -/
def swap : QMat 2 := Matrix.of fun i j => if i = j then 0 else 1
theorem swap_control : (elim 2 swap).val = -1 := by
  rw [elim_eq,gaussDet,Matrix.det_fin_two]
  simp [swap]
theorem zero_control : (elim 2 0).val = 0 := by
  rw [elim_eq,gaussDet,Matrix.det_fin_two]
  simp

theorem vacuous {n r : ℕ} (U : Board n Bool) (h : n+1 < r) :
    free U r = ⟨true,3⟩ := by rw [free,if_pos h]

theorem empty_reject {D d n : ℕ} (l : V n → ℕ) (A : Board n ℕ) (h : D < d) :
    (check (write D d l (marks []) A).val (trial 0 (d-D)).val).val ≠ true := by
  intro g
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  change (∑ i : Fin 0, (trial 0 (d-D)).val i) = d-D at e
  simp at e
  omega

/-- The paper's figure, lexicographic band bits, not a scan. -/
def fig : Bits 2 := fun i => if i.val ∈ [0,1,2,4,7,9,11] then 1 else 0

def figureCheck : Bool :=
  let a := (run [0,1,1,0,0] fig 6 9).val
  match a.result with
  | none => false
  | some (S,t) =>
    match S.rows 5 7 with
    | none => false
    | some R =>
      a.M == [0,4] && t == 1 && R.rhs == 1 &&
      (check S fun i => if i.val = 0 then 1 else 0).val &&
      !(check S fun i => if i.val = 1 then 1 else 0).val

def noPrev : Bits 1 := fun i => if i.val = 0 then 0 else 1

#guard (run [0] (allBits 0) 3 4).val.result.isSome
#guard (run [0] (allBits 0) 3 4).ops == (run [0] (allBits 0) (10^40) (10^40)).ops
#guard (run [1,0] (allBits 1) 3 5).val.result.isNone
#guard !(prev (levels 3 [1,0]).val (upper (levels 3 [1,0]).val noPrev).val).val
#guard (run [1,1,0] (allBits 2) 3 4).val.result.isNone
#guard (run [1,1,0] (allBits 2) 3 5).val.result.isSome
#guard (run [1,0,1,0] (allBits 2) 3 8).val.result.isNone
#guard figureCheck
end Steps32.Controls
