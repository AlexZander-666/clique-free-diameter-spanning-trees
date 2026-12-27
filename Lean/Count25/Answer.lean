import Count25.Explicit
import Count25.Examples

/-! # Question 25 — arbitrary-parameter rule and complete excess-three table -/

open SimpleGraph
namespace Count25
open Rule

/-- Single entry point. The type of each length vector has w+1 natural coordinates.
The template universe depends only on w. Trial lengths test nonemptiness; *all*
members, with no restrictions on the final isomorphism, occur in the last field. -/
structure ExactRule (w d r : ℕ) : Prop where
  finite : (Rule.codeSpace w).Finite
  bounds : ∀ Z ∈ Rule.pool w d r, Z ∈ Rule.codeSpace w ∧ Z.1.length ≤ w ∧
    (∀ A ∈ Z.1, Nat.card A.V ≤ 2*w + 2)
  compressed : ∀ Z ∈ Rule.pool w d r,
    Nat.card (Layout.build Z.1 (Layout.floorVec (Rule.flags Z.2))).V ≤ 4*w + 2
  test : ∀ Z : Rule.Code w, Layout.Template w r Z.1 →
    ((∃ u, Member Z d u) ↔ Member Z d (Rule.trial Z d))
  upper : ∀ {V : Type} [Finite V] (G : SimpleGraph V), Admissible w d r G → tau G ≤ best w d r
  nonempty : (Rule.answers w d r).Nonempty
  witness : ∀ Z ∈ Rule.answers w d r, Member Z d (Rule.trial Z d)
  output : ∀ Z ∈ Rule.answers w d r, ∀ u, Member Z d u →
    Admissible w d r (Rule.expand Z u).G ∧ tau (Rule.expand Z u).G = best w d r
  all : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    Admissible w d r G ∧ tau G = best w d r ↔
    ∃ Z ∈ Rule.answers w d r, ∃ u, Member Z d u ∧ Nonempty ((Rule.expand Z u).G ≃g G)

theorem question25 (w d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) : ExactRule w d r :=
  ⟨codeSpace_finite w,fun _ m ↦ pool_bound m,fun Z m ↦
    Rule.compressed Z.1 (Rule.flags Z.2) (pool_iff.mp m).1,
   fun _ c ↦ Rule.nonempty_iff c,fun _ a ↦ Rule.optimal a,
   has_answer w hd hr,fun _ m ↦ Rule.witness m,fun _ m _ h ↦ Rule.output hd hr m h,
   fun G ↦ Rule.exact hd hr G⟩

theorem question25_three (d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    best 3 d r = (Explicit.row d r).value ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Admissible 3 d r G ∧ tau G = (Explicit.row d r).value ↔
      ∃ (P : Net) (x : Layout.Vec), (Explicit.row d r).wins P ∧
        (Explicit.row d r).height + (x 0 + x 1) = d ∧
        Nonempty ((Layout.build [P] x).G ≃g G)) :=
  ⟨Explicit.value hd hr,fun G ↦ Explicit.equality hd hr G⟩

end Count25
