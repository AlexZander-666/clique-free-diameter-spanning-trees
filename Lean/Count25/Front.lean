import Count25.Finite

/-! # A single bounded-size nonemptiness test for a whole run family -/

open SimpleGraph
namespace Count25
namespace Layout

open Net

theorem min_span (L : List Net) (x : Vec) : span L nilVec ≤ span L x :=
  match L with
  | [] => Nat.zero_le _
  | A :: T => Nat.add_le_add (Nat.zero_le _) (Nat.add_le_add_left (min_span T (tail x)) A.ht)

theorem front_span (L : List Net) (k : ℕ) : span L (push k nilVec) = k + span L nilVec :=
  match L with
  | [] => rfl
  | _ :: _ => congrArg (k + ·) (Nat.zero_add _).symm

theorem permit_front (L : List Net) (x : Vec) (k : ℕ) (h : Permit L x) :
    Permit L (push k nilVec) :=
  match L with
  | [] => trivial
  | _ :: T =>
    have first := h.1.imp_right fun e ↦ Nat.eq_zero_of_le_zero ((min_span T (tail x)).trans_eq e)
    have rest : Permit T nilVec :=
      (congrArg (Permit T) (show push 0 nilVec = nilVec from
        funext (fun i ↦ match i with | 0 => rfl | _+1 => rfl))).mp
          (permit_front T (tail x) 0 h.2)
    ⟨first,rest⟩

theorem right_shift {A : Net} {q q' d : ℕ} (h : q ≤ q') (a : A.Good q d) : A.Good q' d :=
  ⟨a.1,fun x ↦ (a.2 x).trans (Nat.add_le_add_right h A.ht)⟩

theorem prefix_bound (A : Net) (T : List Net) (x : Vec) (k q q' : ℕ)
    (total : q + span (A :: T) x = q' + span (A :: T) (push k nilVec)) :
    q + x 0 ≤ q' + k :=
  have le := min_span T (tail x)
  have eq : q + (x 0 + (A.ht + span T (tail x))) = q' + (k + (A.ht + span T nilVec)) :=
    total
  by omega


theorem at_zero : push 0 nilVec = nilVec :=
  funext (fun i ↦ match i with | 0 => rfl | _+1 => rfl)

theorem unroll (A : Net) (T : List Net) (x : Vec) (q : ℕ) :
    q + span (A :: T) x = q + x 0 + A.ht + span T (tail x) :=
  (Nat.add_assoc _ _ _).symm.trans (Nat.add_assoc _ _ _).symm

theorem rows_front (L : List Net) (x : Vec) (k q q' d : ℕ)
    (total : q + span L x = q' + span L (push k nilVec)) (h : Rows L x q d) :
    Rows L (push k nilVec) q' d :=
  match L with
  | [] => trivial
  | A :: T =>
    have le := prefix_bound A T x k q q' total
    have eq : q + x 0 + A.ht + span T (tail x) = q' + k + A.ht + span T nilVec :=
      (unroll A T x q).symm.trans (total.trans (unroll A T (push k nilVec) q'))
    have sub := rows_front T (tail x) 0 (q + x 0 + A.ht) (q' + k + A.ht) d
      (eq.trans (congrArg (fun v ↦ q' + k + A.ht + span T v) at_zero.symm)) h.2
    ⟨right_shift le h.1,(congrArg (fun v ↦ Rows T v (q' + k + A.ht) d) at_zero).mp sub⟩

/-- The first and last gaps are included even when they have length zero.
The nonemptiness test changes only where extra *bridges* go. -/
noncomputable def trial (L : List Net) (d : ℕ) : Vec := push (d - span L nilVec) nilVec

theorem fits_trial (L : List Net) (d : ℕ) : (∃ x, Fits L x d) ↔ Fits L (trial L d) d :=
  ⟨fun ⟨x,hx,hp,hr⟩ ↦
    have base := (min_span L x).trans_eq hx
    have ht : span L (trial L d) = d :=
      (front_span _ _).trans (Nat.sub_add_cancel base)
    ⟨ht,permit_front _ _ _ hp,rows_front _ _ _ 0 0 _ (congrArg (0 + ·) (hx.trans ht.symm)) hr⟩,
    fun h ↦ ⟨_,h⟩⟩


theorem span_sum (L : List Net) (x : Vec) :
    span L x = span L nilVec + ∑ i ∈ Finset.range (L.length + 1), x i :=
  match L with
  | [] =>
    have h := Finset.sum_range_succ x 0
    have a := (congrArg (fun s : Finset ℕ ↦ ∑ i ∈ s, x i) Finset.range_zero).trans
      (Finset.sum_empty)
    (Nat.zero_add _).symm.trans
      (congrArg (0 + ·) (((Nat.zero_add _).symm.trans (congrArg (· + x 0) a.symm)).trans h.symm))
  | A :: T =>
    have a := span_sum T (tail x)
    have e : ∑ i ∈ Finset.range (T.length + 1 + 1), x i =
        (∑ i ∈ Finset.range (T.length + 1), tail x i) + x 0 :=
      Finset.sum_range_succ' x _
    have a0 : span (A :: T) nilVec = A.ht + span T nilVec := Nat.zero_add _
    have ax : span (A :: T) x = x 0 + (A.ht + span T (tail x)) := rfl
    have ln : (A :: T).length = T.length + 1 := rfl
    have sumEq : ∑ i ∈ Finset.range ((A :: T).length + 1), x i =
        (∑ i ∈ Finset.range (T.length + 1), tail x i) + x 0 := e
    by omega


theorem base_bound (L : List Net) (c : Clean L) :
    span L nilVec ≤ mass L + L.length :=
  match L with
  | [] => le_rfl
  | A :: T =>
    have e := A.ht_bound c.1
    have f := base_bound T c.2.2
    have ax : span (A :: T) nilVec = A.ht + span T nilVec := Nat.zero_add _
    have m : mass (A :: T) = A.cost + mass T := rfl
    have len : (A :: T).length = T.length+1 := rfl
    by omega


/-- Coordinates above the number of runs do not occur in the graph, terminal test,
or any of the unbounded inequalities. -/
theorem relevant (L : List Net) (x y : Vec) (a : ∀ i, i ≤ L.length → x i = y i) :
    build L x = build L y ∧ span L x = span L y ∧ (Permit L x ↔ Permit L y) ∧
      ∀ q d, Rows L x q d ↔ Rows L y q d :=
  have e := a 0 (Nat.zero_le _)
  match L with
  | [] => ⟨congrArg point.extend e,e,Iff.rfl,fun _ _ ↦ Iff.rfl⟩
  | A :: T =>
    have b := relevant T (tail x) (tail y)
      (fun i hi ↦ a (i+1) (Nat.succ_le_succ hi))
    ⟨congrArg₂ (fun B k ↦ (A.join B).extend k) b.1 e,
      congrArg₂ Nat.add e (congrArg (A.ht + ·) b.2.1),
      and_congr (or_congr_right (iff_of_eq (congrArg (· = 0) b.2.1))) b.2.2.1,
      fun q d ↦ and_congr (iff_of_eq (congrArg (fun n ↦ A.Good (q + n) d) e))
        ((b.2.2.2 _ d).trans (iff_of_eq
          (congrArg (fun n ↦ Rows T (tail y) (q + n + A.ht) d) e)))⟩

theorem fit_coords (L : List Net) (x y : Vec) (d : ℕ)
    (a : ∀ i, i ≤ L.length → x i = y i) : Fits L x d ↔ Fits L y d :=
  have h := relevant L x y a
  and_congr (iff_of_eq (congrArg (· = d) h.2.1)) (and_congr h.2.2.1 (h.2.2.2 0 d))

end Layout
end Count25
