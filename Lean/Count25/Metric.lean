import Count25.Separator
import Count25.Invariant

/-! # Full distances under a one-vertex join -/

open SimpleGraph
namespace Count25
variable {A B V : Type} {G : SimpleGraph A} {H : SimpleGraph B}

/-- A label increasing by at most one on each edge bounds a genuine shortest distance. -/
theorem metric_band (hc : G.Connected) (l : A → ℕ)
    (hl : ∀ ⦃a b⦄, G.Adj a b → l b ≤ l a + 1) (x y : A) :
    l y ≤ l x + G.dist x y :=
  let ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  (walk_band hl p).trans_eq (congrArg (l x + ·) hp)

theorem metric_map (hc : G.Connected) (f : A → B)
    (hf : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y) (x y : A) :
    H.dist (f x) (f y) ≤ G.dist x y :=
  have hb : ∀ ⦃u v⦄, G.Adj u v → H.dist (f x) (f v) ≤ H.dist (f x) (f u) + 1 :=
    fun {_ _} e ↦ (hf e).elim (bfs_band _)
      (fun a ↦ (congrArg (H.dist (f x)) a.symm).trans_le (Nat.le_succ _))
  (metric_band hc (H.dist (f x) ∘ f) hb x y).trans_eq
    ((congrArg (· + G.dist x y) dist_self).trans (Nat.zero_add _))

theorem metric_iso (e : G ≃g H) (hc : G.Connected) (x y : A) :
    H.dist (e x) (e y) = G.dist x y :=
  have rev := metric_map (e.connected_iff.mp hc) e.symm
    (fun _ _ h ↦ Or.inl (e.symm.map_adj_iff.mpr h)) (e x) (e y)
  le_antisymm (metric_map hc e (fun _ _ h ↦ Or.inl (e.map_adj_iff.mpr h)) x y)
    ((congrArg₂ G.dist (e.symm_apply_apply x) (e.symm_apply_apply y)).symm.trans_le rev)

namespace Glue
variable (g : Glue A B V) (hg : G.Connected) (hh : H.Connected)
include hg hh

theorem dist_left (x y : A) : (g.join G H).dist (g.i x) (g.i y) = G.dist x y :=
  have proj := metric_map (g.connected_join G H hg hh) g.p
    (fun _ _ h ↦ g.project G H h) (g.i x) (g.i y)
  le_antisymm (metric_map hg g.i
    (fun _ _ h ↦ Or.inl (comap_adj.mp (g.incl_left G H h))) x y)
    ((congrArg₂ G.dist (g.pi x) (g.pi y)).symm.trans_le proj)

theorem dist_right (x y : B) : (g.join G H).dist (g.j x) (g.j y) = H.dist x y :=
  (congrArg (fun T : SimpleGraph V ↦ T.dist (g.j x) (g.j y)) (g.flip_join G H).symm).trans
    (g.flip.dist_left hh hg x y)


/-- A cross distance is a sum. Both upper and lower bounds are exact, also at the cut. -/
theorem dist_cross (x : A) (y : B) :
    (g.join G H).dist (g.i x) (g.j y) = G.dist x g.a + H.dist g.b y :=
  let J := g.join G H
  have hc := g.connected_join G H hg hh
  have via : J.dist (g.i g.a) (g.j y) = H.dist g.b y :=
    (congrArg (fun u ↦ J.dist u (g.j y)) g.meet).trans (g.dist_right hg hh g.b y)
  have ub : J.dist (g.i x) (g.j y) ≤ G.dist x g.a + H.dist g.b y :=
    (hc.dist_triangle (v := g.i g.a)).trans_eq
      (congrArg₂ Nat.add (g.dist_left hg hh x g.a) via)
  let f (v : V) := G.dist x (g.p v) + H.dist g.b (g.q v)
  have fi : ∀ u, f (g.i u) = G.dist x u :=
    fun u ↦ (congrArg₂ Nat.add (congrArg (G.dist x) (g.pi u))
      ((congrArg (H.dist g.b) (g.qi u)).trans dist_self)).trans (Nat.add_zero _)
  have fj : ∀ v, f (g.j v) = G.dist x g.a + H.dist g.b v :=
    fun v ↦ congrArg₂ Nat.add (congrArg (G.dist x) (g.pj v)) (congrArg (H.dist g.b) (g.qj v))
  have fb : ∀ ⦃u v⦄, J.Adj u v → f v ≤ f u + 1 :=
    fun {_ _} e ↦ ((g.adj_iff G H).mp e).elim
      (fun ⟨u,v,h,a,b⟩ ↦ ((congrArg f b).symm.trans (fi v)).trans_le
        ((bfs_band x h).trans_eq (congrArg Nat.succ ((fi u).symm.trans (congrArg f a)))))
      (fun ⟨u,v,h,a,b⟩ ↦ ((congrArg f b).symm.trans (fj v)).trans_le
        ((Nat.add_le_add_left (bfs_band g.b h) (G.dist x g.a)).trans_eq
          ((Nat.add_assoc _ _ _).symm.trans
            (congrArg Nat.succ ((fj u).symm.trans (congrArg f a))))))
  le_antisymm ub ((fj y).symm.trans_le ((metric_band hc f fb (g.i x) (g.j y)).trans_eq
    ((congrArg (· + J.dist (g.i x) (g.j y)) ((fi x).trans dist_self)).trans (Nat.zero_add _))))

end Glue
end Count25
