import LinkShape
open G32.Cost G32Address Steps32
namespace Link32
variable {w : ℕ}

/-- Constant alphabet, cons cells share their tails. -/
def makeWords (q : ℕ) : (n : ℕ) → Job (List (Fin n → Fin q))
  | 0 => ⟨[Fin.elim0],16⟩
  | n+1 =>
    let t := makeWords q n
    let P := List.finRange q ×ˢ t.val
    ⟨P.map (fun p => Fin.cons (α := fun _ => Fin q) p.1 p.2),
       t.ops + 16 + 16*q + 32*P.length⟩

theorem make_correct (q n : ℕ) (h : 2 ≤ q) :
    (makeWords q n).val = words q n ∧ (makeWords q n).val.length = q^n ∧
      (makeWords q n).ops ≤ 160*q^n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [makeWords]⟩
  | succ n ih =>
    obtain ⟨e,l,t⟩ := ih
    rw [makeWords,words,pow_succ]
    simp only [List.length_map,List.length_product,List.length_finRange,l]
    refine ⟨by rw [e],Nat.mul_comm ..,?_⟩
    have a : q^n*2 ≤ q^n*q := Nat.mul_le_mul_left _ h
    have b : 1*q ≤ q^n*q := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    rw [Nat.mul_comm q (q^n)]
    omega

def generate (w : ℕ) : Job (List (Address w)) :=
  if w = 0 then ⟨[pathAddr w],64⟩ else
    let A := makeWords 4 (w-1)
    let B := makeWords 2 (edgeCap w)
    let S := (List.finRange 2 ×ˢ List.finRange 3) ×ˢ A.val
    let P := S ×ˢ B.val
    ⟨P,A.ops + B.ops + 320 + 32*S.length + 32*P.length⟩

theorem gen_ok (w : ℕ) : (generate w).val = schedule w ∧
    (generate w).ops ≤ 800*(schedule w).length := by
  rw [generate,schedule]
  split
  · exact ⟨rfl,by change 64 ≤ 800*1; decide⟩
  next z =>
    obtain ⟨a,u,x⟩ := make_correct 4 (w-1) (by decide)
    obtain ⟨b,v,y⟩ := make_correct 2 (edgeCap w) (by decide)
    have e : 1 ≤ 4^(w-1) := Nat.one_le_pow _ _ (by decide)
    have f : 1 ≤ 2^edgeCap w := Nat.one_le_pow _ _ (by decide)
    have j := Nat.mul_le_mul_left (6*4^(w-1)) f
    have k := Nat.mul_le_mul_right (2^edgeCap w) (show 1 ≤ 6*4^(w-1) by omega)
    refine ⟨by dsimp; rw [a,b],?_⟩
    simp only [List.length_product,List.length_finRange,u,v,← a,← b,show (2:ℕ)*3=6 from rfl]
    omega

def allowance (w : ℕ) := G32Algo.unitBudget (4*w+2) (w+1)

theorem size_cost (w : ℕ) : 1+w+edgeCap w ≤ allowance w := by
  unfold allowance G32Algo.unitBudget edgeCap
  have h : 2*(1+w) + (w*(w+5)+2*(3*w+1)) ≤ 2*(4*w+2)^3 := by
    ring_nf
    omega
  omega

/-- Materialize each mask once, fold the shape symbols right to left, then
    copy each segment and flag once. Includes record creation. -/
def prepare (a : Address w) : Job (List ℕ × Steps32.Bits w) :=
  ⟨(tailOf a,a.2),96 + 20*edgeCap w + 64*(w-1) + 28*(shape a).length + 20*(tailOf a).length⟩

theorem prepare_le (a : Address w) : (prepare a).ops ≤ 200*allowance w := by
  have h := size_cost w
  have t := limits a
  unfold prepare
  dsimp only
  omega
end Link32
