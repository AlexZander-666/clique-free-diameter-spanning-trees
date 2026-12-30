import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/- Structural costs. A tail [b₁,...,b_D] gives widths [1,1+b₁,...,1+b_D].
   The state a is the excess of the previous layer. -/
namespace G32.Cost

def twiceBand (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: T => b*(b+1) + 2*(a+1)*(b+1) + twiceBand b T

theorem charge (a : ℕ) (L : List ℕ) :
    twiceBand a L ≤ L.sum*(L.sum+5) + 2*L.length + 2*a*(L.sum+1) := by
  induction L generalizing a with
  | nil => exact Nat.zero_le _
  | cons b T ih =>
    rw [twiceBand,List.sum_cons,List.length_cons]
    refine le_trans (Nat.add_le_add_left (ih b) _) ?_
    exact (Nat.le_add_right _ (2*a*T.sum)).trans_eq (by ring)

def edgeCap (w : ℕ) := (w*(w+5) + 2*(3*w+1))/2

theorem band (L : List ℕ) (w : ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1) :
    twiceBand 0 L / 2 ≤ edgeCap w := by
  have t := charge 0 L
  rw [hw,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at t
  unfold edgeCap
  omega

/-- For positive w: two initial gaps, three terminal gaps and one four-way
    symbol per potential break (no break, break with 0, 1 or ≥2 singletons).
    The final field is the padded band bit mask. -/
abbrev Address (w : ℕ) :=
  ((Fin 2 × Fin 3) × (Fin (w-1) → Fin 4)) × (Fin (edgeCap w) → Fin 2)

theorem capacity (w : ℕ) :
    Fintype.card (Address w) = 6 * 4^(w-1) * 2^edgeCap w := by
  simp [Address]

/-- A single pass with any nonnegative per-address work under the indicated
    cap. The bound also covers any filtered subsequence of the address space. -/
theorem work (w C : ℕ) (A : Finset (Address w)) (cost : Address w → ℕ)
    (h : ∀ x ∈ A, cost x ≤ C) :
    ∑ x ∈ A, cost x ≤ 6 * 4^(w-1) * 2^edgeCap w * C := by
  have b := (Finset.card_le_univ A).trans_eq (capacity w)
  calc
    _ ≤ ∑ _x ∈ A, C := Finset.sum_le_sum h
    _ = A.card * C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ b

theorem rows (N p : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun x => x.1 < x.2)).card + p + 1 =
      N.choose 2 + p + 1 := by
  rw [Fintype.card_product_filter_lt,Fintype.card_fin]

end G32.Cost
