import Equality

namespace G32
open Count25 Count25.Layout Count25.Rule
noncomputable section

/-- The first mark, with zero-based slot numbering. -/
def First (L : List Net) (p : Flags) (j : ℕ) :=
  j ≤ L.length ∧ p j = true ∧ ∀ i, i < j → p i = false

def spike (j t : ℕ) : Vec := fun i => if i = j then t else 0

theorem fillFirst (L : List Net) (p : Flags) (j d : ℕ) (first : First L p j)
    (enough : span L (floorVec p) ≤ d) (i : ℕ) (hi : i ≤ L.length) :
    fill L p d i = plus (floorVec p) (spike j (d - span L (floorVec p))) i := by
  induction L generalizing i j d p with
  | nil =>
    have z : j = 0 := Nat.eq_zero_of_le_zero first.1
    have z' : i = 0 := Nat.eq_zero_of_le_zero hi
    subst j
    subst i
    have on := first.2.1
    simp [fill,span,plus,spike,floorVec,push,on] at enough ⊢
    omega
  | cons A T ih =>
    cases j with
    | zero =>
      have on := first.2.1
      have e : span (A::T) (floorVec p) = 1 + (A.ht + span T (floorVec (next p))) :=
        congrArg (· + (A.ht + span T (floorVec (next p))))
          (show floorVec p 0 = 1 from if_pos on)
      rw [e] at enough ⊢
      cases i with
      | zero =>
        rw [fill,if_pos on]
        change d - (A.ht + span T (floorVec (next p))) = floorVec p 0 +
          (d - (1 + (A.ht + span T (floorVec (next p)))))
        rw [show floorVec p 0 = 1 from if_pos on]
        omega
      | succ k =>
        rw [fill,if_pos on]
        change floorVec p (k+1) = floorVec p (k+1) + spike 0 _ (k+1)
        simp [spike]
    | succ j =>
      have off0 := first.2.2 0 (Nat.succ_pos _)
      have no : p 0 ≠ true := by simp [off0]
      have h : First T (next p) j :=
        ⟨Nat.le_of_succ_le_succ first.1,first.2.1,
          fun k hk => first.2.2 (k+1) (Nat.succ_lt_succ hk)⟩
      have e : span (A::T) (floorVec p) = A.ht + span T (floorVec (next p)) :=
        (congrArg (· + (A.ht + span T (floorVec (next p))))
          (show floorVec p 0 = 0 from if_neg no)).trans (Nat.zero_add _)
      rw [e] at enough ⊢
      rw [fill,if_neg no]
      cases i with
      | zero => simp [push,plus,floorVec,off0,spike]
      | succ k =>
        have a := ih (next p) j (d - A.ht) h (by omega) k (Nat.le_of_succ_le_succ hi)
        rw [Nat.sub_sub] at a
        simp only [push,plus,spike,Nat.succ.injEq] at a ⊢
        exact a

/-- Lemma 3 in the complement-row formulation, including T=0. -/
theorem firstIff {w r d j : ℕ} {Z : Code w} (c : Template w r Z.1)
    (f : First Z.1 (flags Z.2) j) (e : span Z.1 (floorVec (flags Z.2)) ≤ d) :
    (∃ x, X Z.1 c.1 (flags Z.2) d x) ↔
      X Z.1 c.1 (flags Z.2) d (spike j (d - span Z.1 (floorVec (flags Z.2)))) := by
  refine ⟨fun a => ?_, fun a => ⟨_,a⟩⟩
  have m := (oneTest c).mp a
  apply (X_iff _ _ _ _ _).mpr
  constructor
  · intro i _ hi
    have ne : i ≠ j := fun e' => by subst i; rw [f.2.1] at hi; contradiction
    exact if_neg ne
  · have sameV : ∀ i, i ≤ Z.1.length →
        vec (Rule.trial Z d) i =
        plus (floorVec (flags Z.2)) (spike j (d - span Z.1 (floorVec (flags Z.2)))) i :=
      fun i hi => (cut_agree _ (len c) i hi).symm.trans (fillFirst _ _ _ d f e i hi)
    exact (fit_coords _ _ _ _ sameV).mp m.2

theorem noMarks (L : List Net) (c : Clean L) (p : Flags) (d : ℕ)
    (h : ∀ i, i ≤ L.length → p i = false) :
    (∃ x, X L c p d x) ↔ Permit L (floorVec p) ∧ span L (floorVec p) = d ∧
    (build L (floorVec p)).G.diam = d := by
  constructor
  · rintro ⟨x,a⟩
    have b := (X_iff _ _ _ _ _).mp a
    have eq : ∀ i, i ≤ L.length → plus (floorVec p) x i = floorVec p i :=
      fun i hi => congrArg (floorVec p i + ·) (a.1 i hi (h i hi))
    have m := (fit_coords L _ _ d eq).mp b.2
    exact ⟨m.2.1,m.1,(rows_iff_diam _ _ _ c m.1).mp m.2.2⟩
  · rintro ⟨m,e,t⟩
    exact ⟨nilVec,(X_iff _ _ _ _ _).mpr ⟨fun _ _ _ => rfl,
      e,m,(rows_iff_diam _ _ _ c e).mpr t⟩⟩

end
end G32
