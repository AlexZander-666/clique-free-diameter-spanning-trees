import Count25.Glue
import Count25.Layers

/-! # A concrete single vertex in a BFS layer is a valid product interface -/

open SimpleGraph
namespace Count25
variable {V : Type} {G : SimpleGraph V} {o z : V} {l : V → ℕ}

/-- The only spanning tree of a tree is itself. -/
theorem tau_of_tree (h : G.IsTree) : tau G = 1 :=
  have mm := isTree_iff_minimal_connected.mp h
  have eq : Trees G = {G} := Set.ext fun _T ↦
    ⟨fun ht ↦ le_antisymm ht.1 (mm.2 ht.2.connected ht.1),
      fun e ↦ (congrArg (fun x ↦ x ∈ Trees G) (Set.mem_singleton_iff.mp e)).mpr ⟨le_rfl,h⟩⟩
  (congrArg Set.ncard eq).trans (Set.ncard_singleton G)

namespace Layered
variable (l : V → ℕ) (z : V)
abbrev Left := {x : V // l x ≤ l z}
abbrev Right := {x : V // l z ≤ l x}

def backL (x : V) : Left l z :=
  if h : l x ≤ l z then ⟨x,h⟩ else ⟨z,le_rfl⟩

def backR (x : V) : Right l z :=
  if h : l z ≤ l x then ⟨x,h⟩ else ⟨z,le_rfl⟩

/-- Explicit retractions, with no arbitrary choice of a side for the common point. -/
def split (only : ∀ x, l x = l z → x = z) : Glue (Left l z) (Right l z) V where
  i := Function.Embedding.subtype _
  j := Function.Embedding.subtype _
  a := ⟨z,le_rfl⟩
  b := ⟨z,le_rfl⟩
  meet := rfl
  cover x := (le_total (l x) (l z)).imp
    (fun h ↦ ⟨⟨x,h⟩,rfl⟩) (fun h ↦ ⟨⟨x,h⟩,rfl⟩)
  p := backL l z
  q := backR l z
  pi u := dif_pos u.property
  qj v := dif_pos v.property
  pj v := if h : l v ≤ l z then
      (dif_pos h).trans (Subtype.ext (only v (le_antisymm h v.property)))
    else dif_neg h
  qi u := if h : l z ≤ l u then
      (dif_pos h).trans (Subtype.ext (only u (le_antisymm u.property h)))
    else dif_neg h

theorem either_side (h : Layered G o l) {x y : V} (e : G.Adj x y) :
    (l x ≤ l z ∧ l y ≤ l z) ∨ (l z ≤ l x ∧ l z ≤ l y) :=
  have a := h.band e
  have b := h.band e.symm
  by omega


/-- Every actual edge belongs to a side; each side is an induced graph. -/
theorem split_eq (h : Layered G o l) (only : ∀ x, l x = l z → x = z) :
    (split l z only).join (G.induce {x | l x ≤ l z}) (G.induce {x | l z ≤ l x}) = G :=
  let g := split l z only
  have le : G ≤ g.join (G.induce {x | l x ≤ l z}) (G.induce {x | l z ≤ l x}) :=
    fun {_ _} e ↦ (g.adj_iff _ _).mpr ((either_side l z h e).elim
      (fun ⟨x,y⟩ ↦ Or.inl ⟨⟨_,x⟩,⟨_,y⟩,induce_adj.mpr e,rfl,rfl⟩)
      (fun ⟨x,y⟩ ↦ Or.inr ⟨⟨_,x⟩,⟨_,y⟩,induce_adj.mpr e,rfl,rfl⟩))
  g.recover _ _ le

/-- The product decomposition applies to the original graph at each singleton level. -/
theorem split_tau (h : Layered G o l) (only : ∀ x, l x = l z → x = z) :
    tau G = tau (G.induce {x | l x ≤ l z}) * tau (G.induce {x | l z ≤ l x}) :=
  (congrArg tau (split_eq l z h only)).symm.trans ((split l z only).tau_join _ _)

theorem split_connected (h : Layered G o l) (only : ∀ x, l x = l z → x = z) :
    (G.induce {x | l x ≤ l z}).Connected ∧ (G.induce {x | l z ≤ l x}).Connected :=
  ((split l z only).connected_iff _ _).mp
    ((congrArg SimpleGraph.Connected (split_eq l z h only)).mpr h.connected)

end Layered
end Count25
