import Count25

/-! Independent signatures for the public statements. -/
open SimpleGraph Count25

namespace Publication

def General : Prop :=
  ∀ w d r : ℕ, 3 ≤ d → 4 ≤ r → ExactRule w d r

def Three : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 4 ≤ r →
    Rule.best 3 d r = (Explicit.row d r).value ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      (3 ≤ d ∧ 4 ≤ r ∧ Nat.card V = d + 1 + 3 ∧ G.Connected ∧ G.diam = d ∧ G.CliqueFree r) ∧
        ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).ncard =
          (Explicit.row d r).value ↔
      ∃ (P : Net) (x : ℕ → ℕ), (Explicit.row d r).wins P ∧
        (Explicit.row d r).height + (x 0 + x 1) = d ∧
        Nonempty ((Layout.build [P] x).G ≃g G))

def Classification : Prop :=
  ∀ w d r : ℕ, 3 ≤ d → 4 ≤ r → ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    ((3 ≤ d ∧ 4 ≤ r ∧ Nat.card V = d + 1 + w ∧ G.Connected ∧ G.diam = d ∧ G.CliqueFree r) ∧
      ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).ncard = Rule.best w d r) ↔
    ∃ Z ∈ Rule.answers w d r, ∃ u : Fin (w+1) → ℕ,
      Rule.Member Z d u ∧ Nonempty ((Rule.expand Z u).G ≃g G)

def Compare : Prop :=
  ∀ {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph U) [DecidableRel G.Adj] [DecidableRel H.Adj],
    (Unrooted.test G H = true ↔ Nonempty (G ≃g H)) ∧
    (Unrooted.answers G H = ∅ ↔ ∀ f, (Unrooted.rejects G H f).Nonempty)

theorem general : General := question25
theorem three : Three := question25_three
theorem classification : Classification := by
  intro w d r hd hr V inst G
  exact (question25 w d r hd hr).all G
theorem compare : Compare := by
  intro V U v u a b G H g h
  exact ⟨Unrooted.correct G H, Unrooted.no G H⟩

end Publication
