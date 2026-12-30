import Counts

namespace Orb.Band
open SimpleGraph
variable {d : ℕ} (P : Band d)

def vertices : P.V ≃ (Σ i : Fin (d+1), Fin (P.extra i.val + 1)) where
  toFun x := ⟨⟨x.val.1,Nat.lt_succ_of_le x.property.1⟩,⟨x.val.2,Nat.lt_succ_of_le x.property.2⟩⟩
  invFun x := ⟨(x.1.val,x.2.val),Nat.le_of_lt_succ x.1.isLt,Nat.le_of_lt_succ x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite P.V := Finite.of_equiv _ P.vertices.symm

/-- Any specified pair on every marked level, independently. -/
structure Labels where
  f : ℕ → ℕ
  g : ℕ → ℕ
  valid : ∀ i, P.cut i → f i ≤ P.extra i ∧ g i ≤ P.extra i ∧ f i ≠ g i

namespace Labels
variable {P} (L : Labels P)

def removed (i x y : ℕ) :=
  (x = L.f i ∧ y = L.g i) ∨ (x = L.g i ∧ y = L.f i)

def graph : SimpleGraph P.V where
  Adj x y := x.val.1 + 1 = y.val.1 ∨ y.val.1 + 1 = x.val.1 ∨
    (x.val.1 = y.val.1 ∧ x.val.2 ≠ y.val.2 ∧
      ¬ (P.cut x.val.1 ∧ L.removed x.val.1 x.val.2 y.val.2))
  symm := by
    constructor
    rintro x y (h|h|⟨e,n,m⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · refine .inr (.inr ⟨e.symm,Ne.symm n,?_⟩)
      rw [← e]
      exact fun ⟨c,t⟩ => m ⟨c,t.elim (fun a => .inr a.symm) (fun a => .inl a.symm)⟩
  loopless := ⟨fun x h => by rcases h with h|h|h <;> omega⟩

theorem keep {k u v x : ℕ} (a : u ≤ k) (b : v ≤ k) (t : x ≤ k) :
    Equiv.swap u v x ≤ k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

noncomputable def numbering (i : ℕ) : Equiv.Perm ℕ := by
  classical
  let e := Equiv.swap (L.f i) 0
  exact if P.cut i then e.trans (Equiv.swap (e (L.g i)) 1) else Equiv.refl _

theorem bounds (i j : ℕ) (a : j ≤ P.extra i) :
    L.numbering i j ≤ P.extra i ∧ (L.numbering i).symm j ≤ P.extra i := by
  classical
  unfold numbering
  by_cases c : P.cut i
  · rw [if_pos c]
    have u := (L.valid i c).1
    have v := (L.valid i c).2.1
    have z := Nat.zero_le (P.extra i)
    have t := P.room i c
    exact ⟨keep (keep u z v) t (keep u z a),keep u z (keep (keep u z v) t a)⟩
  · rw [if_neg c]; exact ⟨a,a⟩

theorem image (i : ℕ) (h : P.cut i) :
    L.numbering i (L.f i) = 0 ∧ L.numbering i (L.g i) = 1 := by
  classical
  have e := Equiv.swap_apply_left (L.f i) 0
  have ne : 0 ≠ Equiv.swap (L.f i) 0 (L.g i) := fun z =>
    (L.valid i h).2.2 ((Equiv.swap _ _).injective (e.trans z))
  unfold numbering
  rw [if_pos h]
  exact ⟨by simp [Equiv.swap_apply_of_ne_of_ne ne Nat.zero_ne_one],Equiv.swap_apply_left ..⟩

theorem identifies (i x y : ℕ) (h : P.cut i) :
    (L.numbering i x + L.numbering i y = 1) ↔ L.removed i x y := by
  have e := L.image i h
  have zero (t : ℕ) : L.numbering i t = 0 ↔ t = L.f i := e.1 ▸ (L.numbering i).injective.eq_iff
  have one (t : ℕ) : L.numbering i t = 1 ↔ t = L.g i := e.2 ▸ (L.numbering i).injective.eq_iff
  unfold removed
  rw [← zero,← one,← one,← zero]
  omega

noncomputable def reindex : P.V ≃ P.V where
  toFun x := ⟨(x.val.1,L.numbering x.val.1 x.val.2),x.property.1,(L.bounds _ _ x.property.2).1⟩
  invFun x := ⟨(x.val.1,(L.numbering x.val.1).symm x.val.2),x.property.1,(L.bounds _ _ x.property.2).2⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((L.numbering x.val.1).symm_apply_apply _))
  right_inv x := Subtype.ext (Prod.ext rfl ((L.numbering x.val.1).apply_symm_apply _))

noncomputable def standard : L.graph ≃g P.G where
  toEquiv := L.reindex
  map_rel_iff' := by
    intro x y
    simp only [G,reindex,graph,Equiv.coe_fn_mk]
    refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun e => ?_))
    rw [← e]
    exact and_congr (not_congr (L.numbering _).injective.eq_iff)
      (not_congr (and_congr_right (L.identifies _ _ _)))

theorem compare {Q : Band d} (N : Labels Q) (hd : 3 ≤ d) :
    Nonempty (L.graph ≃g N.graph) ↔ P.Match Q false ∨ P.Match Q true :=
  Iff.trans ⟨fun ⟨e⟩ => ⟨L.standard.symm.trans (e.trans N.standard)⟩,
    fun ⟨e⟩ => ⟨L.standard.trans (e.trans N.standard.symm)⟩⟩ (P.iso Q hd)

end Labels
end Orb.Band
