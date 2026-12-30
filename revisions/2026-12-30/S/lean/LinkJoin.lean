import LinkGlue
open G32Address Count25 SimpleGraph
namespace Link32
variable {L R : List ℕ} {B C : Bits}

def includeHit {T : Type} (i : Ix L ↪ T) (B : Bits) (x y : T) :=
  ∃ u v, hit L B u v ∧ i u = x ∧ i v = y

theorem hit_split (g : Boundary L R) (h : Ends L) (n : (edges 0 0 L).length = B.length)
    (x y : Ix (L++R)) :
    hit (L++R) (B++C) x y ↔ includeHit g.g.i B x y ∨ includeHit g.g.j C x y := by
  unfold hit
  rw [split_E L R h,List.zip_append n,List.zip_map_left,List.mem_append]
  constructor
  · rintro (a|a)
    · obtain ⟨i,j,_,_,_⟩ := edge_sound (List.of_mem_zip a).1
      obtain ⟨u,e⟩ := List.mem_iff_get.mp (show xy (L++R) x ∈ pts L from i)
      obtain ⟨v,f⟩ := List.mem_iff_get.mp (show xy (L++R) y ∈ pts L from List.mem_cons_of_mem _ j)
      change xy L u = _ at e
      change xy L v = _ at f
      refine .inl ⟨u,v,?_,xy_inj _ ((g.left u).trans e),xy_inj _ ((g.left v).trans f)⟩
      unfold hit
      rw [e,f]; exact a
    · obtain ⟨⟨⟨p,q⟩,b⟩,m,t⟩ := List.mem_map.mp a
      change ((shift L.length p,shift L.length q),b) = _ at t
      obtain ⟨tt,rfl⟩ := Prod.mk.inj t
      obtain ⟨ex,ey⟩ := Prod.mk.inj tt
      obtain ⟨i,j,_,_,_⟩ := edge_sound (List.of_mem_zip m).1
      obtain ⟨u,e⟩ := List.mem_iff_get.mp (show p ∈ pts R from i)
      obtain ⟨v,f⟩ := List.mem_iff_get.mp (show q ∈ pts R from List.mem_cons_of_mem _ j)
      change xy R u = p at e
      change xy R v = q at f
      subst p q
      exact .inr ⟨u,v,m,xy_inj _ ((g.right u).trans ex),xy_inj _ ((g.right v).trans ey)⟩
  · rintro (⟨u,v,m,rfl,rfl⟩|⟨u,v,m,rfl,rfl⟩)
    · rw [g.left,g.left]; exact .inl m
    · rw [g.right,g.right]; exact .inr (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem join_graph (g : Boundary L R) (h : Ends L) (n : (edges 0 0 L).length = B.length) :
    g.g.join (G32Address.graph L B) (G32Address.graph R C) =
      G32Address.graph (L++R) (B++C) := by
  ext x y
  rw [Glue.adj_iff]
  change _ ↔ x ≠ y ∧ (hit _ _ _ _ ∨ hit _ _ _ _)
  rw [hit_split g h n,hit_split g h n]
  constructor
  · rintro (⟨u,v,⟨ne,a|a⟩,rfl,rfl⟩|⟨u,v,⟨ne,a|a⟩,rfl,rfl⟩)
    · exact ⟨g.g.i.injective.ne ne,.inl (.inl ⟨u,v,a,rfl,rfl⟩)⟩
    · exact ⟨g.g.i.injective.ne ne,.inr (.inl ⟨v,u,a,rfl,rfl⟩)⟩
    · exact ⟨g.g.j.injective.ne ne,.inl (.inr ⟨u,v,a,rfl,rfl⟩)⟩
    · exact ⟨g.g.j.injective.ne ne,.inr (.inr ⟨v,u,a,rfl,rfl⟩)⟩
  · rintro ⟨ne,(⟨u,v,a,rfl,rfl⟩|⟨u,v,a,rfl,rfl⟩)|(⟨u,v,a,rfl,rfl⟩|⟨u,v,a,rfl,rfl⟩)⟩
    · exact .inl ⟨u,v,⟨fun e => ne (congrArg _ e),.inl a⟩,rfl,rfl⟩
    · exact .inr ⟨u,v,⟨fun e => ne (congrArg _ e),.inl a⟩,rfl,rfl⟩
    · exact .inl ⟨v,u,⟨fun e => ne (congrArg _ e),.inr a⟩,rfl,rfl⟩
    · exact .inr ⟨v,u,⟨fun e => ne (congrArg _ e),.inr a⟩,rfl,rfl⟩

theorem lay_dist {T : Type} (G : SimpleGraph T) (o : T) (l : T → ℕ) :
    Layered G o l ↔ G.Connected ∧ ∀ i, G.dist o i = l i := by
  exact ⟨fun a => ⟨a.connected,a.dist⟩,fun ⟨a,b⟩ => (funext b : G.dist o = l) ▸ bfs_layered a o⟩

theorem layer_split (g : Boundary L R) (h : Ends L) (n : (edges 0 0 L).length = B.length) :
    Layered (G32Address.graph (L++R) (B++C)) 0 (lev (L++R)) ↔
    Layered (G32Address.graph L B) 0 (lev L) ∧ Layered (G32Address.graph R C) 0 (lev R) := by
  let G := G32Address.graph L B
  let H := G32Address.graph R C
  rw [← join_graph g h n,← g.root,lay_dist,lay_dist,lay_dist,g.g.connected_iff]
  have left (a : G.Connected) (b : H.Connected) (i : Ix L) :
      (g.g.join G H).dist (g.g.i 0) (g.g.i i) = lev (L++R) (g.g.i i) ↔ G.dist 0 i = lev L i := by
    rw [g.g.dist_left a b,lev,g.left]; rfl
  have right (a : G.Connected) (b : H.Connected) (e : G.dist 0 (last L) = L.length) (j : Ix R) :
      (g.g.join G H).dist (g.g.i 0) (g.g.j j) = lev (L++R) (g.g.j j) ↔ H.dist 0 j = lev R j := by
    rw [g.g.dist_cross a b,g.a,g.b,e,lev,g.right]
    exact Nat.add_left_cancel_iff
  constructor
  · rintro ⟨⟨a,b⟩,u⟩
    have el := fun i => (left a b i).mp (u _)
    exact ⟨⟨a,el⟩,b,fun j => (right a b ((el _).trans (end_level L)) j).mp (u _)⟩
  · rintro ⟨⟨a,el⟩,⟨b,er⟩⟩
    refine ⟨⟨a,b⟩,fun i => ?_⟩
    rcases g.g.cover i with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (left a b x).mpr (el _)
    · exact (right a b ((el _).trans (end_level L)) y).mpr (er _)
end Link32
