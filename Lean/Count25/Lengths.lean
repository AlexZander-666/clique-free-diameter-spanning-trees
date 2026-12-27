import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi

/-! # Integral bridge lengths and the bounded feasibility test -/

open Finset
namespace Count25.Lengths

variable {ι : Type}

/-- The set of lower rows holding on one and the same nonnegative vector. -/
def Meets (rows : Finset (Finset ι × ℕ)) (x : ι → ℕ) : Prop :=
  ∀ a ∈ rows, a.2 ≤ ∑ i ∈ a.1, x i

/-- Truncating every component at a common bound preserves any bounded lower row. -/
theorem clipRow (s : Finset ι) (x : ι → ℕ) (b c : ℕ) (hb : c ≤ b)
    (h : c ≤ ∑ i ∈ s, x i) : c ≤ ∑ i ∈ s, min (x i) b :=
  if high : ∃ i ∈ s, b ≤ x i then
    let ⟨i, hi, hx⟩ := high
    calc
      c ≤ min (x i) b := hb.trans (min_eq_right hx).symm.le
      _ ≤ ∑ j ∈ s, min (x j) b :=
        single_le_sum (f := fun j ↦ min (x j) b) (fun _ _ ↦ Nat.zero_le _) hi
  else
    h.trans (sum_congr (s₁ := s) rfl fun i hi ↦
      (min_eq_left (le_of_not_ge (fun hxi ↦ high ⟨i, hi, hxi⟩))).symm).le

variable [DecidableEq ι]

/-- Padding one component cannot break a lower row. -/
def pad (j : ι) (a : ℕ) (x : ι → ℕ) (i : ι) : ℕ := x i + if i = j then a else 0

theorem padMeets {rows : Finset (Finset ι × ℕ)} {x : ι → ℕ} (h : Meets rows x)
    (j : ι) (a : ℕ) : Meets rows (pad j a x) :=
  fun z hz ↦ (h z hz).trans (sum_le_sum fun i _ ↦ Nat.le_add_right (x i) _)

variable [Fintype ι]

theorem sumPad (x : ι → ℕ) (j : ι) (a : ℕ) :
    ∑ i, pad j a x i = (∑ i, x i) + a :=
  calc
    _ = (∑ i, x i) + ∑ i, if i = j then a else 0 := sum_add_distrib
    _ = _ := congrArg ((∑ i, x i) + ·)
      ((sum_ite_eq' univ j (fun _ ↦ a)).trans (if_pos (mem_univ j)))

/-- Exact length feasibility equals a finite box test independent of the target total. -/
theorem boxIff (rows : Finset (Finset ι × ℕ)) (b t : ℕ)
    (bound : ∀ z ∈ rows, z.2 ≤ b) :
    (∃ x : ι → ℕ, Meets rows x ∧ ∑ i, x i = t) ↔
    ∃ y : ι → Fin (b + 1), Meets rows (fun i ↦ (y i).val) ∧
      (∑ i, (y i).val) ≤ t ∧ (Nonempty ι ∨ (∑ i, (y i).val) = t) :=
  ⟨fun ⟨x, hx, ht⟩ ↦
    ⟨fun i ↦ ⟨min (x i) b, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     fun z hz ↦ clipRow z.1 x b z.2 (bound z hz) (hx z hz),
     (sum_le_sum (s := univ) fun i _ ↦ min_le_left (x i) b).trans ht.le,
     Classical.or_iff_not_imp_left.mpr fun no ↦
       (sum_congr rfl fun i _ ↦ (no ⟨i⟩).elim).trans ht⟩,
   fun ⟨y, hy, hle, hrest⟩ ↦
    let z := fun i ↦ (y i).val
    hrest.elim
      (fun ⟨j⟩ ↦ ⟨pad j (t - ∑ i, z i) z, padMeets hy _ _,
        (sumPad z j _).trans (Nat.add_sub_of_le hle)⟩)
      (fun heq ↦ ⟨z, hy, heq⟩)⟩

/-- The common length sum permits subtraction of the separating bridge set. -/
theorem complementIff (s : Finset ι) (x : ι → ℕ) (dist base : ℕ) :
    dist + (∑ i ∈ s, x i) ≤ base + ∑ i, x i ↔
      dist - base ≤ ∑ i ∈ sᶜ, x i :=
  have he := sum_compl_add_sum s x
  by omega

end Count25.Lengths
