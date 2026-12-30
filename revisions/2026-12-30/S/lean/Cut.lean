import Vertices
import First
namespace Bridge
open SimpleGraph Count25 Count25.Layout G32
variable {U V : Type} [Finite U]

theorem collision (f : U → V) (sur : Function.Surjective f)
    (size : Nat.card U = Nat.card V + 1) :
    ∃ a b, a ≠ b ∧ f a = f b ∧ ∀ x y, x ≠ y → f x = f y → s(x,y) = s(a,b) := by
  have ni : ¬ Function.Injective f := fun inj => by
    have := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨a,b,e,ne⟩ := ni
  let g : {x : U // x ≠ a} → V := fun x => f x.val
  have sg : Function.Surjective g := by
    intro v
    obtain ⟨u,rfl⟩ := sur v
    by_cases h : u = a
    · exact ⟨⟨b,Ne.symm ne⟩,e.symm.trans (congrArg f h.symm)⟩
    · exact ⟨⟨u,h⟩,rfl⟩
  have less : Nat.card {x : U // x ≠ a} < Nat.card U :=
    Finite.card_subtype_lt (x := a) (fun h => h rfl)
  have eq : Nat.card {x : U // x ≠ a} = Nat.card V := by
    have := Nat.card_le_card_of_surjective g sg
    omega
  have inj := ((Nat.bijective_iff_surjective_and_card g).mpr ⟨sg,eq⟩).1
  have same (x y : U) (p : x ≠ a) (q : y ≠ a) (k : f x = f y) : x = y :=
    congrArg Subtype.val (inj (a₁ := ⟨x,p⟩) (a₂ := ⟨y,q⟩) k)
  refine ⟨a,b,ne,e,?_⟩
  intro x y n h
  by_cases p : x = a
  · subst x
    rw [same y b (Ne.symm n) (Ne.symm ne) (h.symm.trans e)]
  by_cases q : y = a
  · subst y
    rw [same x b p (Ne.symm ne) (h.trans e),Sym2.eq_swap]
  exact (n (same x y p q h)).elim

omit [Finite U] in
theorem splitCut {G : SimpleGraph U} (conn : G.Connected) (sides : U → Bool)
    (a b : U) (n : sides a ≠ sides b)
    (onlyEdge : ∀ x y, G.Adj x y → sides x ≠ sides y → s(x,y) = s(a,b)) :
    ∀ x y, (G.deleteEdges {s(a,b)}).Reachable x y ↔ sides x = sides y := by
  let H := G.deleteEdges {s(a,b)}
  have stable {x y : U} (w : H.Walk x y) : sides x = sides y := by
    induction w with
    | nil => rfl
    | @cons x y z h _ ih =>
      exact Eq.trans (by_contra fun k => (deleteEdges_adj.mp h).2 (onlyEdge x y h.1 k)) ih
  have all (x : U) : H.Reachable x a ∨ H.Reachable x b := by
    obtain ⟨w⟩ := conn x a
    suffices ∀ y, G.Walk x y → (H.Reachable y a ∨ H.Reachable y b) →
        H.Reachable x a ∨ H.Reachable x b from this a w (.inl (.refl _))
    intro y p
    clear w
    induction p with
    | nil => exact id
    | @cons u v z h _ ih =>
      intro r
      by_cases e : s(u,v) = s(a,b)
      · rcases Sym2.eq_iff.mp e with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact .inl (.refl _)
        · exact .inr (.refl _)
      · have hv : H.Adj u v := deleteEdges_adj.mpr ⟨h,e⟩
        exact (ih r).imp hv.reachable.trans hv.reachable.trans
  intro x y
  refine ⟨fun ⟨w⟩ => stable w,?_⟩
  intro e
  rcases all x with l|l <;> rcases all y with r|r
  · exact l.trans r.symm
  · exact (n ((stable l.some).symm.trans (e.trans (stable r.some)))).elim
  · exact (n ((stable r.some).symm.trans (e.symm.trans (stable l.some)))).elim
  · exact l.trans r.symm
end Bridge
