import Count25.Glue

/-! # Unrooted graph isomorphisms transport the full spanning-tree family -/

open SimpleGraph
namespace Count25
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem pullTwice (e : V ≃ W) (T : SimpleGraph W) :
    (T.comap e).comap e.symm = T :=
  (comap_comap e.symm e).trans ((congrArg (fun f ↦ T.comap f) e.self_comp_symm).trans comap_id)

def pullTree (e : G ≃g H) (T : ↥(Trees H)) : ↥(Trees G) :=
  ⟨T.val.comap e, fun {_ _} h ↦ e.map_adj_iff.mp (T.property.1 (comap_adj.mp h)),
    (Iso.comap e.toEquiv T.val).isTree_iff.mpr T.property.2⟩

/-- The edge-set bijection works even if no root is preserved. -/
def isoTreeEquiv (e : G ≃g H) : ↥(Trees H) ≃ ↥(Trees G) where
  toFun := pullTree e
  invFun := pullTree e.symm
  left_inv T := Subtype.ext (pullTwice e.toEquiv T.val)
  right_inv T := Subtype.ext (pullTwice e.symm.toEquiv T.val)

theorem tau_iso (e : G ≃g H) : tau G = tau H :=
  (Nat.card_coe_set_eq (Trees G)).symm.trans
    ((Nat.card_congr (isoTreeEquiv e).symm).trans (Nat.card_coe_set_eq (Trees H)))

end Count25
