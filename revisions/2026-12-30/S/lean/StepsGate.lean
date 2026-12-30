import StepsCore
namespace Steps32
open Trees32 SimpleGraph Count25
variable {n w : ℕ}

def prev (l : V n → ℕ) (U : Board n Bool) := every fun i =>
  let bad := every fun j => (⟨!(link U j i && decide (l j + 1 = l i)),20⟩ : Job Bool)
  (⟨decide (l i = 0) || !bad.val,bad.ops+6⟩ : Job Bool)

theorem prev_ok (l : V n → ℕ) (U : Board n Bool) :
    (prev l U).val = true ↔
    ∀ i, 0 < l i → ∃ j, (graph U).Adj j i ∧ l j + 1 = l i := by
  unfold prev
  rw [every_iff]
  apply forall_congr'
  intro i
  change (_ || !_) = true ↔ _ → ∃ j, link U j i = true ∧ _
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,
    every_iff,ne_eq,Bool.and_eq_true,not_forall,not_not]
  by_cases h : l i = 0
  · simp [h]
  simp [h,Nat.pos_of_ne_zero h]

theorem prev_le (l : V n → ℕ) (U : Board n Bool) :
    (prev l U).ops ≤ 60*(n+1)^2 := by
  unfold prev every
  refine le_trans (loop_le _ _ (4+(n+1)*(20+8)+6) ?_) ?_
  · intro i
    apply Nat.add_le_add_right
    apply le_trans (loop_le _ _ 20 (fun _ => le_rfl))
    simp [V]
  simp only [V,Fintype.card_fin]
  ring_nf
  omega

def violates (U : Board n Bool) (r : ℕ) (s : V n → Bool) : Job Bool :=
  let k := addUp fun i => (⟨if s i then 1 else 0,3⟩ : Job ℕ)
  let ok := every fun i => every fun j =>
    (⟨decide (s i = true → s j = true → i ≠ j → link U i j = true),22⟩ : Job Bool)
  ⟨decide (k.val = r) && ok.val,k.ops+ok.ops+(5+6*(n+1))⟩

def free (U : Board n Bool) (r : ℕ) : Job Bool :=
  if r > n+1 then ⟨true,3⟩ else
  let a := every fun s =>
    let x := violates U r s
    (⟨!x.val,x.ops+3⟩ : Job Bool)
  ⟨a.val,a.ops+3⟩

def subsetOf (s : V n → Bool) := Finset.univ.filter fun i => s i = true

theorem violation (U : Board n Bool) (r : ℕ) (s : V n → Bool) :
    (violates U r s).val = true ↔ (graph U).IsNClique r (subsetOf s) := by
  have ck : (∑ i, if s i then (1 : ℕ) else 0) = (subsetOf s).card := by
    simp [Finset.sum_boole,subsetOf]
  unfold violates
  simp only [Bool.and_eq_true,decide_eq_true_eq,every_iff,addUp,loop,ck]
  rw [isNClique_iff,and_comm]
  have mem (i : V n) : i ∈ (subsetOf s : Set (V n)) ↔ s i = true := by simp [subsetOf]
  apply and_congr_left
  intro _
  constructor
  · intro h i hi j hj ne
    exact h i j ((mem i).mp hi) ((mem j).mp hj) ne
  · intro h i j hi hj ne
    exact h ((mem i).mpr hi) ((mem j).mpr hj) ne

theorem free_ok (U : Board n Bool) (r : ℕ) :
    (free U r).val = true ↔ (graph U).CliqueFree r := by
  unfold free
  split
  next h =>
    refine iff_of_true rfl ?_
    intro S hS
    have t := Finset.card_le_univ S
    rw [hS.card_eq,Fintype.card_fin] at t
    omega
  next =>
    simp only [every_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,violation]
    constructor
    · intro h S
      let s := fun i => decide (i ∈ S)
      have eq : subsetOf s = S := by ext; simp [s,subsetOf]
      simpa only [eq] using h s
    · exact fun h s => h _

theorem violate_le (U : Board n Bool) (r : ℕ) (s : V n → Bool) :
    (violates U r s).ops ≤ 80*(n+1)^2 := by
  unfold violates addUp every
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add
    (loop_le _ _ 3 (fun _ => le_rfl)) (loop_le _ _ (4+(n+1)*(22+8)) ?_)) (5+6*(n+1))) ?_
  · intro i
    apply le_trans (loop_le _ _ 22 (fun _ => le_rfl))
    simp [V]
  simp only [V,Fintype.card_fin]
  ring_nf
  omega

theorem free_le (U : Board n Bool) (r : ℕ) :
    (free U r).ops ≤ 100*(2^(n+1)*(n+1)^2) := by
  have t := Nat.one_le_pow (n+1) 2 (by decide)
  have a := Nat.mul_le_mul_left (2^(n+1)) (Nat.one_le_pow 2 (n+1) (by omega))
  simp only [mul_one] at a
  unfold free
  split
  · change 3 ≤ _
    omega
  refine le_trans (Nat.add_le_add_right (loop_le _ _ (80*(n+1)^2+3)
    (fun s => Nat.add_le_add_right (violate_le U r s) 3)) 3) ?_
  simp only [Fintype.card_fun,V,Fintype.card_fin,Fintype.card_bool]
  rw [Nat.mul_add _ _ 8, Nat.mul_add _ _ 3, mul_left_comm _ 80]
  omega

def gate (l : V n → ℕ) (U : Board n Bool) (r : ℕ) : Job Bool :=
  let a := prev l U
  if a.val then
    let b := free U r
    ⟨b.val,a.ops+b.ops+2⟩
  else ⟨false,a.ops+2⟩

theorem gate_le (l : V n → ℕ) (U : Board n Bool) (r : ℕ) :
    (gate l U r).ops ≤ 62*(n+1)^2 + 100*(2^(n+1)*(n+1)^2) := by
  have a := prev_le l U
  have b := free_le U r
  have c := Nat.one_le_pow 2 (n+1) (by omega)
  unfold gate
  dsimp only
  split <;> dsimp only <;> omega

theorem gate_ok (L : List ℕ) (bits : Bits w) (r : ℕ) :
    let l := (levels n L).val
    let U := (upper l bits).val
    (gate l U r).val = true ↔ Layered (graph U) 0 l ∧ (graph U).CliqueFree r := by
  intro l U
  have a : (prev l U).val = true ↔ Layered (graph U) 0 l :=
    (prev_ok _ _).trans ⟨fun h => ⟨(zero_level L 0).mpr rfl,
      fun x e => ((zero_level L x).mp e).symm,fun {_ _} a => inBand l bits a,h⟩,fun h => h.prev⟩
  rw [← a,← free_ok]
  unfold gate
  dsimp only
  split <;> rename_i e <;> simp [e]
end Steps32
