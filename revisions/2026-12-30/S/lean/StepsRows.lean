import StepsDist
namespace Steps32
open Trees32 SimpleGraph
variable {n p : ℕ}

structure Row (p : ℕ) where
  coeff : Fin p → Bool
  rhs : ℕ

/-- Natural variables implement the p domain constraints. The total is an
    equality, and below-D targets are rejected before emitting a system. -/
structure System (n p : ℕ) where
  total : ℕ
  rows : Board n (Option (Row p))

def same (x y a : ℕ) := decide (x ≤ a ↔ y ≤ a)

def emit (D : ℕ) (l : V n → ℕ) (M : Fin p → ℕ) (A : Board n ℕ) (i j : V n) :
    Job (Option (Row p)) :=
  if i < j then
    let c := tab fun k => (⟨same (l i) (l j) (M k),10⟩ : Job Bool)
    ⟨some ⟨c.val,A i j - D⟩,c.ops+10⟩
  else ⟨none,3⟩

def write (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ) (A : Board n ℕ) :
    Job (System n p) :=
  let out := tab fun i => tab fun j => emit D l M A i j
  ⟨⟨d-D,out.val⟩,out.ops+6*p+7⟩

def trial (p t : ℕ) : Job (Fin p → ℕ) :=
  tab fun k => ⟨if k.val = 0 then t else 0,4⟩

def dot (c : Fin p → Bool) (x : Fin p → ℕ) :=
  addUp fun k => (⟨if c k then x k else 0,5⟩ : Job ℕ)

def test (x : Fin p → ℕ) : Option (Row p) → Job Bool
  | none => ⟨true,2⟩
  | some R =>
    let z := dot R.coeff x
    ⟨decide (R.rhs ≤ z.val),z.ops+5⟩

def check (S : System n p) (x : Fin p → ℕ) : Job Bool :=
  let total := addUp fun i => (⟨x i,2⟩ : Job ℕ)
  let pass := every fun i => every fun j => test x (S.rows i j)
  ⟨decide (total.val = S.total) && pass.val,total.ops + pass.ops + 5⟩

def contribution (l : V n → ℕ) (M : Fin p → ℕ) (x : Fin p → ℕ) (i j : V n) :=
  ∑ k, if same (l i) (l j) (M k) then x k else 0

def Family (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ) (G : SimpleGraph (V n))
    (x : Fin p → ℕ) :=
  D ≤ d ∧ (∑ k, x k) = d-D ∧ ∀ i j, G.dist i j ≤ D + contribution l M x i j

theorem contrib_symm (l : V n → ℕ) (M : Fin p → ℕ) (x : Fin p → ℕ) (i j : V n) :
    contribution l M x i j = contribution l M x j i := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [same,decide_eq_true_eq]
  split_ifs <;> first | rfl | tauto

theorem emitted (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ) (A : Board n ℕ) (i j : V n) :
    ((write D d l M A).val.rows i j).isSome = true ↔ i < j := by
  change (emit D l M A i j).val.isSome = true ↔ _
  unfold emit
  split <;> rename_i h <;> simp [h]

theorem row_count (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ) (A : Board n ℕ) :
    (Finset.univ.filter fun z : V n × V n =>
       ((write D d l M A).val.rows z.1 z.2).isSome = true).card + p + 1 =
    (n+1).choose 2 + p + 1 := by
  simp only [emitted]
  exact G32.Cost.rows _ _

theorem check_ok (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ)
    (U : Board n Bool) (conn : (graph U).Connected) (x : Fin p → ℕ) :
    (D ≤ d ∧ (check (write D d l M (dist U).val).val x).val = true) ↔
    Family D d l M (graph U) x := by
  let S := (write D d l M (dist U).val).val
  have row (i j : V n) : (test x (S.rows i j)).val = true ↔
      (i < j → (graph U).dist i j ≤ D + contribution l M x i j) := by
    change (test x (emit D l M (dist U).val i j).val).val = true ↔ _
    unfold emit
    split
    next e =>
      change decide ((dist U).val i j - D ≤ contribution l M x i j) = true ↔ _
      rw [decide_eq_true_eq,dist_eq U conn,Nat.sub_le_iff_le_add']
      simp [e]
    next e => simp [test,e]
  change (D ≤ d ∧ (check S x).val = true) ↔ _
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,every_iff,row]
  constructor
  · rintro ⟨h,t,b⟩
    refine ⟨h,t,fun i j => ?_⟩
    rcases lt_trichotomy i j with a|a|a
    · exact b i j a
    · simp [a]
    · rw [dist_comm,contrib_symm]; exact b j i a
  · exact fun h => ⟨h.1,h.2.1,fun i j _ => h.2.2 i j⟩

theorem write_le (D d : ℕ) (l : V n → ℕ) (M : Fin p → ℕ)
    (A : Board n ℕ) (h : p ≤ n+1) :
    (write D d l M A).ops ≤ 90*(n+1)^3 := by
  have b (i j : V n) : (emit D l M A i j).ops ≤ 4+(n+1)*(10+8)+10 := by
    unfold emit
    split
    · apply Nat.add_le_add_right
      refine le_trans (loop_le _ _ 10 (fun _ => le_rfl)) ?_
      rw [Fintype.card_fin]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    · change 3 ≤ _
      omega
  unfold write
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (grid_le _ _ _ b) (6*p)) 7) ?_
  ring_nf
  omega

theorem trial_le (p t : ℕ) : (trial p t).ops ≤ 4+p*(4+8) := by
  refine le_trans (loop_le _ _ 4 (fun _ => le_rfl)) ?_
  simp

theorem check_le (S : System n p) (x : Fin p → ℕ) (h : p ≤ n+1) :
    (check S x).ops ≤ 90*(n+1)^3 := by
  have b (R : Option (Row p)) : (test x R).ops ≤ 4+(n+1)*(5+8)+5 := by
    cases R with
    | none => change 2 ≤ _; omega
    | some R =>
      rw [test]
      apply Nat.add_le_add_right
      refine le_trans (loop_le _ _ 5 (fun _ => le_rfl)) ?_
      rw [Fintype.card_fin]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  unfold check every addUp
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add
    (loop_le _ _ 2 (fun _ => le_rfl)) (loop_le _ _ (4+(n+1)*(4+(n+1)*(5+8)+5+8)) ?_)) 5) ?_
  · intro i
    refine le_trans (loop_le _ _ _ (fun j => b (S.rows i j))) ?_
    simp [V]
  simp only [V,Fintype.card_fin]
  ring_nf
  omega
end Steps32
