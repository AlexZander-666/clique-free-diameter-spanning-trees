import First
import Vertices

open Count25 Count25.Layout Count25.Rule G32 SimpleGraph
namespace G32Algo
noncomputable section
variable {w r d : ℕ} {Z : Code w}

theorem gate :
    Z ∈ pool w d r ↔ Template w r Z.1 ∧
      Signs Z.1 (flags Z.2) (vec (Rule.trial Z d)) ∧
      Fits Z.1 (vec (Rule.trial Z d)) d :=
  (eligible_finite w d r).mem_toFinset

theorem exactGate :
    Z ∈ pool w d r ↔ ∃ h : Template w r Z.1, ∃ x, Family Z.1 h.1 (flags Z.2) d x := by
  simp only [family_iff]
  constructor
  · intro m
    have a := gate.mp m
    exact ⟨a.1,(oneTest a.1).mpr a.2⟩
  · rintro ⟨h,b⟩
    exact gate.mpr ⟨h,(oneTest h).mp b⟩

theorem allLengths (h : Template w r Z.1) (u : Rule.Lengths w) :
    Member Z d u ↔ Signs Z.1 (flags Z.2) (vec u) ∧
      Family Z.1 h.1 (flags Z.2) d (extra (flags Z.2) (vec u)) := by
  rw [family_iff]
  exact ⟨fun m => ⟨m.1,(restore h m).1⟩,fun ⟨s,f⟩ =>
    ⟨s,(fit_coords _ _ _ _ (recover _ _ _ s).2).mp ((X_iff _ _ _ _ _).mp f).2⟩⟩

theorem activeSlots {u v : Rule.Lengths w}
    (e : ∀ i, i ≤ Z.1.length → vec u i = vec v i) :
    (Member Z d u ↔ Member Z d v) ∧ expand Z u = expand Z v := by
  have si : Signs Z.1 (flags Z.2) (vec u) ↔ Signs Z.1 (flags Z.2) (vec v) := by
    constructor
    · intro s
      exact sign_of _ _ _ fun i h => e i h ▸ sign_get _ _ _ s i h
    · intro s
      exact sign_of _ _ _ fun i h => (e i h).symm ▸ sign_get _ _ _ s i h
  exact ⟨and_congr si (fit_coords _ _ _ _ e),(relevant _ _ _ e).1⟩

/-- Smallest parameters. The terminal case of fill ignores the flag. -/
theorem fitsOnly (hd : 3 ≤ d) (r : ℕ) :
    let Z : Code 0 := ([],fun _ => false)
    Template 0 r Z.1 ∧ Fits Z.1 (vec (Rule.trial Z d)) d ∧
    ¬ Signs Z.1 (flags Z.2) (vec (Rule.trial Z d)) ∧ Z ∉ pool 0 d r := by
  let Z : Code 0 := ([],fun _ => false)
  have t : Template 0 r Z.1 := ⟨trivial,fun _ h => (List.not_mem_nil h).elim,rfl,trivial⟩
  have f : Fits Z.1 (vec (Rule.trial Z d)) d := ⟨rfl,trivial,trivial⟩
  have n : ¬ Signs Z.1 (flags Z.2) (vec (Rule.trial Z d)) :=
    fun s => Bool.false_ne_true ((sign_get _ _ _ s 0 le_rfl).mpr (show 0 < d by omega))
  exact ⟨t,f,n,fun m => n (gate.mp m).2.1⟩

/-- The old 121 boundary actually passes Fits. -/
theorem oldBoundary :
    ∃ P : Net, Template 1 4 [P] ∧ Classify.one P ∧
      let Z : Code 1 := ([P],fun _ => false)
      Fits Z.1 (vec (Rule.trial Z 3)) 3 ∧ Z ∉ pool 1 3 4 := by
  obtain ⟨P,t,c,h,_,b,_,n⟩ := G32.boundary
  have s := Classify.std_one c
  refine ⟨P,t,c,⟨?_,⟨Or.inl s.closed,trivial⟩,s.good 0 (by decide),trivial⟩,
    fun m => n (pool_iff.mp m).2⟩
  change 0 + (P.ht + (3 - P.ht)) = 3
  rw [h]

/-- Conversely all three zero tests pass, yet even the minimum span exceeds d. -/
theorem signsOnly :
    ∃ P : Net, Classify.one P ∧
      let Z : Code 2 := ([P,P],fun _ => false)
      Template 2 4 Z.1 ∧ Signs Z.1 (flags Z.2) (vec (Rule.trial Z 3)) ∧
      ¬ Fits Z.1 (vec (Rule.trial Z 3)) 3 ∧ Z ∉ pool 2 3 4 := by
  obtain ⟨P,t,c,h,_⟩ := G32.boundary
  let Z : Code 2 := ([P,P],fun _ => false)
  have tm : Template 2 4 Z.1 :=
    ⟨⟨t.1.1,t.1.2.1,t.1⟩,cons_label (t.2.1 P (List.mem_cons_self ..)) t.2.1,
     by change P.cost + (P.cost + 0) = 2; rw [(Classify.std_one c).cost],
     ⟨t.2.2.2.1,t.2.2.2⟩⟩
  have s : Signs Z.1 (flags Z.2) (vec (Rule.trial Z 3)) := by
    change (false = true ↔ 0 < 0) ∧ (false = true ↔ 0 < 0) ∧
      (false = true ↔ 0 < 3 - P.ht - P.ht)
    rw [h]
    decide
  have n : ¬ Fits Z.1 (vec (Rule.trial Z 3)) 3 := by
    intro a
    have z := (min_span _ _).trans_eq a.1
    change 0 + (P.ht + (0 + (P.ht + 0))) ≤ 3 at z
    omega
  exact ⟨P,c,tm,s,n,fun m => n (gate.mp m).2.2⟩
end
end G32Algo
