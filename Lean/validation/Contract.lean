import Count25

/-! The statement checks below deliberately expand the input graph and the tree objective. -/
open SimpleGraph Count25

example (w d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) : ExactRule w d r :=
  question25 w d r hd hr

example {V : Type} [Finite V] (G : SimpleGraph V) (w d r : ℕ)
    (hd : 3 ≤ d) (hr : 4 ≤ r)
    (n : Nat.card V = d + 1 + w) (c : G.Connected)
    (diam : G.diam = d) (hf : G.CliqueFree r) :
    ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).ncard ≤ Rule.best w d r :=
  (question25 w d r hd hr).upper G ⟨hd,hr,n,c,diam,hf⟩

example {V : Type} [Finite V] (G : SimpleGraph V) (w d r : ℕ)
    (hd : 3 ≤ d) (hr : 4 ≤ r) :
    ((3 ≤ d ∧ 4 ≤ r ∧ Nat.card V = d + 1 + w ∧ G.Connected ∧ G.diam = d ∧ G.CliqueFree r) ∧
      ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).ncard = Rule.best w d r) ↔
    ∃ Z ∈ Rule.answers w d r, ∃ u : Fin (w+1) → ℕ,
      Rule.Member Z d u ∧ Nonempty ((Rule.expand Z u).G ≃g G) :=
  (question25 w d r hd hr).all G

example (d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Rule.best 3 d r = (Explicit.row d r).value ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      (3 ≤ d ∧ 4 ≤ r ∧ Nat.card V = d+1+3 ∧ G.Connected ∧ G.diam = d ∧ G.CliqueFree r) ∧
       ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).ncard =
         (Explicit.row d r).value ↔
      ∃ (P : Net) (x : ℕ → ℕ), (Explicit.row d r).wins P ∧
        (Explicit.row d r).height + (x 0 + x 1) = d ∧
        Nonempty ((Layout.build [P] x).G ≃g G)) :=
  question25_three d r hd hr

open Count25.Classify
example (d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) : Solution 0 d r 0 1 Classify.Empty := Classify.zero hd hr
example (d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) : Solution 1 d r 2 8 (Solo one) := first hd hr
example : Solution 2 3 4 3 60 (Solo twoK4) := second_4_3
example (d : ℕ) (hd : 4 ≤ d) : Solution 2 d 4 4 64 Double := second_4_long hd
example (d r : ℕ) (hd : 3 ≤ d) (hr : 5 ≤ r) : Solution 2 d r 3 100 (Solo twoFull) := second_free hd hr
example : Solution 3 3 4 3 576 (Solo shortK4) := third_4_3
example (d : ℕ) (hd : 4 ≤ d) : Solution 3 d 4 4 800 (Solo longK4) := third_4_long hd
example : Solution 3 3 5 3 864 (Solo shortK5) := third_5_3
example (d : ℕ) (hd : 4 ≤ d) : Solution 3 d 5 4 1200 (Solo longK5) := third_5_long hd
example (d r : ℕ) (hd : 3 ≤ d) (hr : 6 ≤ r) : Solution 3 d r 3 1296 (Solo threeFull) := third_free hd hr
