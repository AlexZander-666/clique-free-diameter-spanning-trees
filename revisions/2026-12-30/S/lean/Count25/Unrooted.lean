import Count25.Invariant
import Count25.Enumerate
import Mathlib.Data.Fintype.Perm

/-! # Unrestricted isomorphism with a checkable positive or negative certificate -/

open SimpleGraph Finset
namespace Count25
namespace Unrooted
variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  (G : SimpleGraph V) (H : SimpleGraph U) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The search is over *all* bijections. Neither end of either graph is distinguished. -/
def answers : Finset (V ≃ U) :=
  univ.filter fun f ↦ ∀ i j, H.Adj (f i) (f j) ↔ G.Adj i j

def rejects (f : V ≃ U) : Finset (V × V) :=
  univ.filter fun p ↦ ¬ (H.Adj (f p.1) (f p.2) ↔ G.Adj p.1 p.2)

theorem accepts (f : V ≃ U) :
    f ∈ answers G H ↔ (∀ i j, H.Adj (f i) (f j) ↔ G.Adj i j) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem yes : (answers G H).Nonempty ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨f,h⟩ ↦ ⟨⟨f,fun {i j} ↦ (accepts G H f).mp h i j⟩⟩,
    fun ⟨e⟩ ↦ ⟨e.toEquiv,(accepts G H e.toEquiv).mpr (fun _ _ ↦ e.map_adj_iff)⟩⟩

theorem mismatch (f : V ≃ U) : (rejects G H f).Nonempty ↔ f ∉ answers G H :=
  ⟨fun ⟨p,hp⟩ h ↦ (mem_filter.mp hp).2 ((accepts G H f).mp h p.1 p.2),
    fun h ↦
      let ⟨i,a⟩ := Classical.not_forall.mp (mt (accepts G H f).mpr h)
      let ⟨j,b⟩ := Classical.not_forall.mp a
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,b⟩⟩⟩

theorem no : (answers G H) = ∅ ↔ ∀ f, (rejects G H f).Nonempty :=
  eq_empty_iff_forall_notMem.trans (forall_congr' fun f ↦ (mismatch G H f).symm)

def test : Bool := decide (0 < (answers G H).card)

theorem correct : test G H = true ↔ Nonempty (G ≃g H) :=
  decide_eq_true_iff.trans (card_pos.trans (yes G H))

theorem prefix_failure (f : V ≃ U) {u v : V} (bad : (u,v) ∈ rejects G H f)
    (e : V ≃ U) (hu : e u = f u) (hv : e v = f v) : e ∉ answers G H :=
  fun h ↦ (mem_filter.mp bad).2
    (Iff.trans (iff_of_eq (congrArg₂ H.Adj hu.symm hv.symm)) ((accepts G H e).mp h _ _))

end Unrooted
end Count25
