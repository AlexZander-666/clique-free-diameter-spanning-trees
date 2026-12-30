import Count25.Graph
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Spanning trees under one-vertex gluing -/

open SimpleGraph
namespace Count25
variable {A B V : Type}

/-- Two embedded vertex sets which cover the ambient type and meet at just the cut vertex.
The two retractions collapse the opposite side to the distinguished point. -/
structure Glue (A B V : Type) where
  i : A ↪ V
  j : B ↪ V
  a : A
  b : B
  meet : i a = j b
  cover : ∀ x, (∃ u, i u = x) ∨ (∃ v, j v = x)
  p : V → A
  q : V → B
  pi : ∀ u, p (i u) = u
  pj : ∀ v, p (j v) = a
  qi : ∀ u, q (i u) = b
  qj : ∀ v, q (j v) = v

/-- A map taking every edge to a reachable pair preserves reachability. -/
theorem liftWalk {G : SimpleGraph A} {H : SimpleGraph B} (f : A → B)
    (h : ∀ ⦃x y⦄, G.Adj x y → H.Reachable (f x) (f y)) {x y : A}
    (p : G.Walk x y) : H.Reachable (f x) (f y) :=
  match p with
  | .nil => Reachable.refl _
  | .cons e w => (h e).trans (liftWalk f h w)

namespace Glue
variable (g : Glue A B V) (G : SimpleGraph A) (H : SimpleGraph B)

def flip : Glue B A V :=
  ⟨g.j,g.i,g.b,g.a,g.meet.symm,fun x ↦ (g.cover x).symm,g.q,g.p,g.qj,g.qi,g.pj,g.pi⟩

/-- The union has no edge joining the two exclusive sides. -/
def join : SimpleGraph V := G.map g.i ⊔ H.map g.j

theorem flip_join : g.flip.join H G = g.join G H := sup_comm _ _

theorem adj_iff {x y : V} : (g.join G H).Adj x y ↔
    (∃ u v, G.Adj u v ∧ g.i u = x ∧ g.i v = y) ∨
    (∃ u v, H.Adj u v ∧ g.j u = x ∧ g.j v = y) :=
  (sup_adj _ _ _ _).trans (or_congr (map_adj g.i _ _ _) (map_adj g.j _ _ _))

theorem incl_left : G ≤ (g.join G H).comap g.i :=
  (map_le_iff_le_comap g.i _ _).mp le_sup_left

theorem incl_right : H ≤ (g.join G H).comap g.j :=
  (map_le_iff_le_comap g.j _ _).mp le_sup_right

theorem project {x y : V} (he : (g.join G H).Adj x y) :
    G.Adj (g.p x) (g.p y) ∨ g.p x = g.p y :=
  (g.adj_iff G H |>.mp he).elim
    (fun ⟨u,v,h,hu,hv⟩ ↦
      have eu := (congrArg g.p hu).symm.trans (g.pi u)
      have ev := (congrArg g.p hv).symm.trans (g.pi v)
      Or.inl ((congrArg₂ G.Adj eu ev).mpr h))
    (fun ⟨u,v,_,hu,hv⟩ ↦
      Or.inr (((congrArg g.p hu).symm.trans (g.pj u)).trans
        ((g.pj v).symm.trans (congrArg g.p hv))))

theorem left_eq : (g.join G H).comap g.i = G :=
  le_antisymm (fun {x y} h ↦
    let e : (g.join G H).Adj (g.i x) (g.i y) := comap_adj.mp h
    (g.project G H e).elim
      (fun hxy ↦ (congrArg₂ G.Adj (g.pi x) (g.pi y)).mp hxy)
      (fun eq ↦ (h.ne (((g.pi x).symm.trans eq).trans (g.pi y))).elim))
    (g.incl_left G H)

theorem right_eq : (g.join G H).comap g.j = H :=
  (congrArg (SimpleGraph.comap g.j) (g.flip_join G H).symm).trans (g.flip.left_eq H G)

theorem join_mono {G' : SimpleGraph A} {H' : SimpleGraph B} (hG : G ≤ G') (hH : H ≤ H') :
    g.join G H ≤ g.join G' H' :=
  sup_le_sup (map_monotone g.i hG) (map_monotone g.j hH)

theorem comap_mono {S T : SimpleGraph V} (f : A → V) (hle : S ≤ T) :
    S.comap f ≤ T.comap f :=
  fun {_ _} ha ↦ comap_adj.mpr (hle (comap_adj.mp ha))

theorem recover {T : SimpleGraph V} (hle : T ≤ g.join G H) :
    g.join (T.comap g.i) (T.comap g.j) = T :=
  have inc : g.join (T.comap g.i) (T.comap g.j) ≤ T :=
    sup_le ((map_le_iff_le_comap g.i _ _).mpr le_rfl)
      ((map_le_iff_le_comap g.j _ _).mpr le_rfl)
  le_antisymm inc fun {_ _} h ↦
    (g.adj_iff _ _).mpr (((g.adj_iff G H).mp (hle h)).elim
      (fun ⟨u,v,_,hu,hv⟩ ↦ Or.inl ⟨u,v,comap_adj.mpr ((congrArg₂ T.Adj hu hv).mpr h),hu,hv⟩)
      (fun ⟨u,v,_,hu,hv⟩ ↦ Or.inr ⟨u,v,comap_adj.mpr ((congrArg₂ T.Adj hu hv).mpr h),hu,hv⟩))


theorem connected_left (hc : (g.join G H).Connected) : G.Connected :=
  have : Nonempty A := ⟨g.a⟩
  have proj : ∀ ⦃x y⦄, (g.join G H).Adj x y → G.Reachable (g.p x) (g.p y) :=
    fun x _ h ↦ (g.project G H h).elim
      (fun a ↦ a.reachable) (fun e ↦ (congrArg (G.Reachable (g.p x)) e).mp (.refl _))
  ⟨fun u v ↦
    let ⟨w⟩ := hc (g.i u) (g.i v)
    (congrArg₂ G.Reachable (g.pi u) (g.pi v)).mp (liftWalk g.p proj w)⟩

theorem connected_right (hc : (g.join G H).Connected) : H.Connected :=
  g.flip.connected_left H G ((congrArg SimpleGraph.Connected (g.flip_join G H)).mpr hc)

theorem connected_join (hg : G.Connected) (hh : H.Connected) : (g.join G H).Connected :=
  have : Nonempty V := ⟨g.i g.a⟩
  have to0 : ∀ x, (g.join G H).Reachable x (g.i g.a) :=
    fun x ↦ (g.cover x).elim
      (fun ⟨u,e⟩ ↦
        let ⟨w⟩ := hg u g.a
        (congrArg (fun v ↦ (g.join G H).Reachable v (g.i g.a)) e).mp
          (liftWalk g.i (fun _ _ a ↦ (comap_adj.mp (g.incl_left G H a)).reachable) w))
      (fun ⟨v,e⟩ ↦
        let ⟨w⟩ := hh v g.b
        (congrArg₂ (g.join G H).Reachable e g.meet.symm).mp
          (liftWalk g.j (fun _ _ a ↦ (comap_adj.mp (g.incl_right G H a)).reachable) w))
  ⟨fun x y ↦ (to0 x).trans (to0 y).symm⟩

theorem connected_iff : (g.join G H).Connected ↔ G.Connected ∧ H.Connected :=
  ⟨fun h ↦ ⟨g.connected_left G H h, g.connected_right G H h⟩,
    fun ⟨a,b⟩ ↦ g.connected_join G H a b⟩

theorem order_iff {G' : SimpleGraph A} {H' : SimpleGraph B} :
    g.join G H ≤ g.join G' H' ↔ G ≤ G' ∧ H ≤ H' :=
  ⟨fun h ↦ ⟨((g.incl_left G H).trans (comap_mono g.i h)).trans_eq (g.left_eq G' H'),
    ((g.incl_right G H).trans (comap_mono g.j h)).trans_eq (g.right_eq G' H')⟩,
    fun ⟨h,h'⟩ ↦ g.join_mono G H h h'⟩


/-- Minimal connected spanning subgraphs split at a cut vertex. -/
theorem tree_iff : (g.join G H).IsTree ↔ G.IsTree ∧ H.IsTree :=
  ⟨fun ht ↦
    have hm := isTree_iff_minimal_connected.mp ht
    have cc := (g.connected_iff G H).mp hm.1
    ⟨isTree_iff_minimal_connected.mpr
      ⟨cc.1, fun {S} hs hle ↦
        ((g.order_iff G H).mp
          (hm.2 (g.connected_join S H hs cc.2) (g.join_mono S H hle le_rfl))).1⟩,
     isTree_iff_minimal_connected.mpr
      ⟨cc.2, fun {T} ht' hle ↦
        ((g.order_iff G H).mp
          (hm.2 (g.connected_join G T cc.1 ht') (g.join_mono G T le_rfl hle))).2⟩⟩,
   fun ⟨hg,hh⟩ ↦
    have m := isTree_iff_minimal_connected.mp hg
    have n := isTree_iff_minimal_connected.mp hh
    isTree_iff_minimal_connected.mpr
      ⟨g.connected_join G H m.1 n.1, fun {_T} hT hle ↦
        have eq := g.recover G H hle
        have c := (g.connected_iff _ _).mp ((congrArg SimpleGraph.Connected eq).mpr hT)
        have l := (g.order_iff _ _).mp (eq.trans_le hle)
        (g.join_mono G H (m.2 c.1 l.1) (n.2 c.2 l.2)).trans_eq eq⟩⟩

/-- Restriction and union are mutually inverse on spanning tree edge sets. -/
def treeEquiv : ↥(Trees (g.join G H)) ≃ ↥(Trees G) × ↥(Trees H) where
  toFun T :=
    have eq := g.recover G H T.property.1
    have le := (g.order_iff _ _).mp (eq.trans_le T.property.1)
    have ht := (g.tree_iff _ _).mp ((congrArg SimpleGraph.IsTree eq).mpr T.property.2)
    (⟨T.val.comap g.i,le.1,ht.1⟩,⟨T.val.comap g.j,le.2,ht.2⟩)
  invFun P :=
    ⟨g.join P.1.val P.2.val, g.join_mono _ _ P.1.property.1 P.2.property.1,
      (g.tree_iff _ _).mpr ⟨P.1.property.2,P.2.property.2⟩⟩
  left_inv T := Subtype.ext (g.recover G H T.property.1)
  right_inv _P := Prod.ext (Subtype.ext (g.left_eq _ _)) (Subtype.ext (g.right_eq _ _))

/-- The product rule, also valid for a shared singleton between consecutive runs. -/
theorem tau_join : tau (g.join G H) = tau G * tau H :=
  calc
    _ = Nat.card ↥(Trees (g.join G H)) := (Nat.card_coe_set_eq _).symm
    _ = Nat.card (↥(Trees G) × ↥(Trees H)) := Nat.card_congr (g.treeEquiv G H)
    _ = _ := (Nat.card_prod _ _).trans (congrArg₂ Nat.mul
      (Nat.card_coe_set_eq _) (Nat.card_coe_set_eq _))

end Glue
end Count25
