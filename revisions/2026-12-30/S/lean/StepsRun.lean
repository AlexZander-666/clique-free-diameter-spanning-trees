import StepsTrial
import StepsTree
import StepsGate
namespace Steps32
open Trees32 SimpleGraph Count25
variable {n w p : ℕ}

abbrev Result (n p : ℕ) := Option (System n p × ℚ)

def issue (D d : ℕ) (l : V n → ℕ) (U : Board n Bool) (M : Fin p → ℕ) :
    Job (Result n p) :=
  let A := dist U
  let S := write D d l M A.val
  let x := trial p (d-D)
  let b := check S.val x.val
  let c := A.ops+S.ops+x.ops+b.ops+12
  if b.val then
    let t := trees U
    ⟨some (S.val,t.val),c+t.ops+8⟩
  else ⟨none,c⟩

def process (D d r : ℕ) (l : V n → ℕ) (U : Board n Bool) (M : List ℕ) :
    Job (Result n M.length) :=
  let t := gate l U r
  if t.val && decide (D ≤ d) then
    let z := issue D d l U (marks M)
    ⟨z.val,t.ops+z.ops+6⟩
  else ⟨none,t.ops+6⟩

structure Description (n : ℕ) where
  l : V n → ℕ
  U : Board n Bool
  M : List ℕ
  result : Result n M.length

/-- Input widths are 1,1+L[0],...,1+L[D-1]. Only this one compressed
    width string and the corresponding bits are consumed. The output refers
    to the materialized template, without expanding any paths. -/
def run (L : List ℕ) (bits : Bits w) (d r : ℕ) : Job (Description (w+L.length)) :=
  let a := decode (w+L.length) L bits
  let l := a.val.1
  let U := a.val.2.1
  let M := a.val.2.2
  let z := process L.length d r l U M
  ⟨⟨l,U,M,z.val⟩, 10*L.length+18+a.ops+z.ops⟩

theorem issue_le (D d : ℕ) (l : V n → ℕ) (U : Board n Bool)
    (M : Fin p → ℕ) (h : p ≤ n+1) :
    (issue D d l U M).ops ≤ 600*(n+1)^3 := by
  have a := Steps32.dist_le U
  have b := write_le D d l M (dist U).val h
  have c := trial_le p (d-D)
  have e := check_le (write D d l M (dist U).val).val (trial p (d-D)).val h
  have t := trees_le U
  unfold issue
  dsimp only
  split <;> dsimp only <;> ring_nf at * <;> omega

theorem process_le (D d r : ℕ) (l : V n → ℕ) (U : Board n Bool)
    (M : List ℕ) (h : M.length ≤ n+1) :
    (process D d r l U M).ops ≤ 670*(n+1)^3 + 100*(2^(n+1)*(n+1)^2) := by
  have a := gate_le l U r
  have b := issue_le D d l U (marks M) h
  have c := (powers (n+1) (by omega)).2
  have t := Nat.one_le_pow 3 (n+1) (by omega)
  unfold process
  dsimp only
  split <;> dsimp only <;> omega

theorem process_ok (D d r : ℕ) (L : List ℕ) (bits : Bits w)
    (q : Regular (levels n L).val D (markScan L 0 0).val) :
    let l := (levels n L).val
    let U := (upper l bits).val
    let M := (markScan L 0 0).val
    let G := graph U
    ∀ S t, (process D d r l U M).val = some (S,t) ↔
      Layered G 0 l ∧ G.CliqueFree r ∧ (∃ x, Family D d l (marks M) G x) ∧
      S = (write D d l (marks M) (dist U).val).val ∧ t = (tau G : ℚ) := by
  intro l U M G S t
  have g : (gate l U r).val = true ↔ Layered G 0 l ∧ G.CliqueFree r :=
    gate_ok L bits r
  unfold process
  dsimp only
  split
  next h =>
    obtain ⟨e,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,f⟩ := g.mp e
    have hd := of_decide_eq_true b
    have reg : Regular l D M := q
    rw [trial_ok a reg,← check_ok _ _ _ _ _ a.connected]
    unfold issue
    dsimp only
    rw [show (tau G : ℚ) = (trees U).val from (trees_ok U).symm]
    split <;> rename_i c <;> simp only [a,f,hd,c,true_and,Option.some.injEq,Prod.mk.injEq]
    · exact and_congr eq_comm eq_comm
    · simp
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,g] at h
    refine ⟨(by intro e; cases e),?_⟩
    rintro ⟨a,f,⟨x,b⟩,_⟩
    exact (h ⟨⟨a,f⟩,b.1⟩).elim

theorem run_ok (L : List ℕ) (bits : Bits w) (d r : ℕ) (hw : L.sum = w) :
    let z := (run L bits d r).val
    let G := graph z.U
    ∀ S t, z.result = some (S,t) ↔
      Layered G 0 z.l ∧ G.CliqueFree r ∧ (∃ x, Family L.length d z.l (marks z.M) G x) ∧
      S = (write L.length d z.l (marks z.M) (dist z.U).val).val ∧ t = (tau G : ℚ) :=
  process_ok L.length d r L bits (regular L (congrArg (· + L.length) hw.symm))

theorem family_readback (L : List ℕ) (bits : Bits w) (d r : ℕ) (hw : L.sum = w) :
    let z := (run L bits d r).val
    ∀ S t, z.result = some (S,t) → ∀ x,
      (check S x).val = true ↔ Family L.length d z.l (marks z.M) (graph z.U) x := by
  intro z S t e x
  obtain ⟨a,_,⟨y,b⟩,eq,_⟩ := (run_ok L bits d r hw S t).mp e
  rw [eq,← check_ok _ _ _ _ _ a.connected]
  exact (and_iff_right b.1).symm

theorem local_le (L : List ℕ) (bits : Bits w) (d r : ℕ) :
    let N := w+L.length+1
    (run L bits d r).ops ≤ 920*N^3+100*(2^N*N^2) := by
  intro N
  let n := w+L.length
  let a := decode n L bits
  have u : a.ops ≤ 220*N^3 := decode_le L bits (by unfold n; omega)
  have v : a.val.2.2.length ≤ n+1 :=
    (marks_le L 0 0).2.trans (by unfold n; omega)
  have z := process_le L.length d r a.val.1 a.val.2.1 a.val.2.2 v
  have t : L.length+1 ≤ N := by unfold N; omega
  obtain ⟨f,g⟩ := powers N (by omega)
  change 10*L.length+18+a.ops+(process L.length d r a.val.1 a.val.2.1 a.val.2.2).ops ≤ _
  change _ ≤ 670*N^3+100*(2^N*N^2) at z
  omega

/-- No per-address charge hypothesis, no enumeration, no dependence on r or d.
    The inequality also holds for every bit string that fails the filters. -/
theorem budget (L : List ℕ) (bits : Bits w) (d r : ℕ) (h : L.length ≤ 3*w+1) :
    (run L bits d r).ops ≤ 920*G32Algo.unitBudget (4*w+2) (w+1) := by
  have t : w+L.length+1 ≤ 4*w+2 := by omega
  have a := Nat.pow_le_pow_left t 3
  have b := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by decide) t)
    (Nat.pow_le_pow_left t 2)
  unfold G32Algo.unitBudget
  apply le_trans (local_le L bits d r)
  omega
end Steps32
