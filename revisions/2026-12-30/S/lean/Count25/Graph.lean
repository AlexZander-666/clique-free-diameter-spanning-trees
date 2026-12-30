import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card

/-! # Original graph domain and strict spanning tree monotonicity -/

namespace Count25
open SimpleGraph
variable {V : Type} {G H : SimpleGraph V}

/-- The whole original domain, without a chosen root or a saturation hypothesis. -/
def Admissible (w d r : ℕ) (G : SimpleGraph V) : Prop :=
  3 ≤ d ∧ 4 ≤ r ∧ Nat.card V = d + 1 + w ∧ G.Connected ∧ G.diam = d ∧ G.CliqueFree r

/-- The tree uses the whole vertex type, including vertices on bridges. -/
def Trees (G : SimpleGraph V) : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree}

/-- Cardinality of spanning trees as edge sets. -/
noncomputable def tau (G : SimpleGraph V) : ℕ := (Trees G).ncard

/-- An old tree is still present after any edge additions. -/
theorem trees_subset (h : G ≤ H) : Trees G ⊆ Trees H :=
  fun _ hT ↦ ⟨hT.1.trans h, hT.2⟩

/-- A singleton edge on distinct vertices has no cycle. -/
theorem edge_acyclic {u v : V} (ne : u ≠ v) : (edge u v).IsAcyclic :=
  (bot_sup_eq (edge u v)) ▸
    (isAcyclic_add_edge_iff_of_not_reachable u v
       (fun p ↦ ne (reachable_bot.mp p))).mpr isAcyclic_bot

/-- A genuinely new edge belongs to a tree outside the old family. -/
theorem new_tree {u v : V} (hc : H.Connected) (huv : H.Adj u v) (hno : ¬G.Adj u v) :
    ∃ T ∈ Trees H, T ∉ Trees G :=
  let ⟨T, he, hT, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
    ((edge_le_iff H).mpr (Or.inr huv)) (edge_acyclic huv.ne)
  ⟨T, ⟨hT, ht⟩, fun bad ↦
    ((edge_le_iff G).mp (he.trans bad.1)).elim huv.ne hno⟩

/-- Finite connected supergraphs have strictly more trees when a new edge is present. -/
theorem tau_strict [Finite V] (hc : H.Connected) (h : G ≤ H)
    {u v : V} (huv : H.Adj u v) (hno : ¬G.Adj u v) : tau G < tau H :=
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (trees_subset h)).mpr (new_tree hc huv hno))

/-- A connected graph contributes a strictly positive value. -/
theorem tau_pos [Finite V] (hc : G.Connected) : 0 < tau G :=
  (Set.ncard_pos (Trees G).toFinite).mpr hc.exists_isTree_le

end Count25
