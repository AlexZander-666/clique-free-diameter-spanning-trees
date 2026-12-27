import Count25.Graph

/-! # Distance layers from the original metric, and the converse -/

open SimpleGraph
namespace Count25

variable {V : Type} {G H : SimpleGraph V} {o z u v : V} {l : V → ℕ} {d : ℕ}

/-- A rooted layer certificate, before the non-root diameter comparisons. -/
structure Layered (G : SimpleGraph V) (o : V) (l : V → ℕ) : Prop where
  zero : l o = 0
  unique : ∀ x, l x = 0 → o = x
  band : ∀ ⦃a b⦄, G.Adj a b → l b ≤ l a + 1
  prev : ∀ x, 0 < l x → ∃ y, G.Adj y x ∧ l y + 1 = l x

/-- Every point along a shortest walk has its prescribed level. -/
theorem level_on_shortest (p : G.Walk o v) (hp : p.length = G.dist o v)
    (i : ℕ) (hi : i ≤ p.length) : G.dist o (p.getVert i) = i :=
  (length_eq_dist_of_subwalk hp (p.isSubwalk_take i)).symm.trans
    ((p.take_length i).trans (inf_eq_left.mpr hi))

/-- Actual BFS layers at every level out to a given endpoint. -/
theorem level_exists (hc : G.Connected) (hv : G.dist o v = d) (i : ℕ) (hi : i ≤ d) :
    ∃ u, G.dist o u = i :=
  let ⟨p, hp⟩ := hc.exists_walk_length_eq_dist o v
  ⟨p.getVert i, level_on_shortest p hp i (hi.trans (hp.trans hv).symm.le)⟩

theorem bfs_prev (hc : G.Connected) (o v : V) (hv : 0 < G.dist o v) :
    ∃ u, G.Adj u v ∧ G.dist o u + 1 = G.dist o v :=
  let ⟨p, hp⟩ := hc.exists_walk_length_eq_dist o v
  let i := p.length - 1
  have he : i + 1 = p.length := Nat.sub_add_cancel (hv.trans_eq hp.symm)
  have hi : i < p.length := he.le
  have eqv : p.getVert (i+1) = v := (congrArg p.getVert he).trans p.getVert_length
  ⟨p.getVert i, (congrArg (G.Adj (p.getVert i)) eqv).mp (p.adj_getVert_succ hi),
    (congrArg Nat.succ (level_on_shortest p hp i hi.le)).trans (he.trans hp)⟩

theorem bfs_band (o : V) (h : G.Adj u v) : G.dist o v ≤ G.dist o u + 1 :=
  have rel := h.diff_dist_adj (u := o)
  by omega

theorem bfs_layered (hc : G.Connected) (o : V) : Layered G o (G.dist o) :=
  ⟨dist_self, fun _ h ↦ hc.dist_eq_zero_iff.mp h,
    fun _ _ h ↦ bfs_band _ h, bfs_prev hc o⟩


/-- Bands give a lower bound along every walk, without assuming connectivity. -/
theorem walk_band (h : ∀ ⦃a b⦄, G.Adj a b → l b ≤ l a + 1)
    {a b : V} (p : G.Walk a b) : l b ≤ l a + p.length :=
  match p with
  | .nil => le_rfl
  | .cons e q =>
    have a1 := walk_band h q
    have a2 := Nat.add_le_add_right (h e) q.length
    a1.trans (a2.trans_eq (Nat.add_right_comm _ 1 q.length))

/-- Predecessors construct a walk of exactly the declared length. -/
theorem Layered.witness (h : Layered G o l) (x : V) :
    ∃ p : G.Walk o x, p.length = l x :=
  Nat.strongRecOn (motive := fun n ↦ ∀ v, l v = n → ∃ p : G.Walk o v, p.length = l v)
    (l x) (fun _n ih v hv ↦
      if hz : l v = 0 then
        have eo := h.unique v hz
        have hp : ∃ p : G.Walk o o, p.length = l o := ⟨.nil, h.zero.symm⟩
        (congrArg (fun t ↦ ∃ p : G.Walk o t, p.length = l t) eo).mp hp
      else
        let ⟨u, hu, he⟩ := h.prev v (Nat.pos_of_ne_zero hz)
        let ⟨p, hp⟩ := ih (l u) (he.trans hv).le u rfl
        ⟨p.concat hu, (p.length_concat hu).trans ((congrArg Nat.succ hp).trans he)⟩)
    x rfl

theorem Layered.connected (h : Layered G o l) : G.Connected :=
  have : Nonempty V := ⟨o⟩
  ⟨fun a b ↦
    let ⟨p, _⟩ := h.witness a
    let ⟨q, _⟩ := h.witness b
    p.reachable.symm.trans q.reachable⟩

theorem Layered.dist (h : Layered G o l) (x : V) : G.dist o x = l x :=
  let ⟨p, hp⟩ := h.witness x
  let ⟨q, hq⟩ := h.connected.exists_walk_length_eq_dist o x
  le_antisymm ((dist_le p).trans_eq hp)
    ((walk_band h.band q).trans_eq
      ((congrArg (· + q.length) h.zero).trans ((Nat.zero_add _).trans hq)))

/-- The retained diameter witness and the extra comparisons are both necessary. -/
theorem Layered.diam_iff [Finite V] (h : Layered G o l) (hz : l z = d) :
    G.diam = d ↔ ∀ a b, G.dist a b ≤ d :=
  have : Nonempty V := ⟨o⟩
  have ht : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp h.connected
  ⟨fun hd _ _ ↦ (dist_le_diam ht).trans_eq hd,
   fun all ↦
     let ⟨a,b,e⟩ := G.exists_dist_eq_diam
     le_antisymm (e.symm.trans_le (all a b))
       (((h.dist z).trans hz).symm.trans_le (dist_le_diam ht))⟩


theorem Layered.enlarge (h : Layered G o l) (inc : G ≤ H)
    (bands : ∀ ⦃a b⦄, H.Adj a b → l b ≤ l a + 1) : Layered H o l :=
  ⟨h.zero, h.unique, bands, fun x hx ↦
    let ⟨y, hy, e⟩ := h.prev x hx
    ⟨y, inc hy, e⟩⟩

/-- Extending a subgraph inside its bands preserves the exact diameter. -/
theorem Layered.keep_diameter [Finite V] (h : Layered G o l) (hz : l z = d)
    (diam : G.diam = d) (inc : G ≤ H)
    (bands : ∀ ⦃a b⦄, H.Adj a b → l b ≤ l a + 1) : H.diam = d :=
  ((h.enlarge inc bands).diam_iff hz).mpr fun a b ↦
    ((h.connected a b).dist_anti inc).trans ((h.diam_iff hz).mp diam a b)

theorem new_edge_bands (h : Layered G o l) (hl : l u ≤ l v + 1) (hr : l v ≤ l u + 1)
    {a b : V} (e : (G ⊔ edge u v).Adj a b) : l b ≤ l a + 1 :=
  (sup_adj _ _ _ _ |>.mp e).elim (fun e0 ↦ h.band e0)
    fun e1 ↦ ((edge_adj _ _ _ _ |>.mp e1).1).elim
      (fun ⟨ea, eb⟩ ↦ (congrArg l eb).trans_le (hr.trans_eq (congrArg (fun t ↦ l t + 1) ea.symm)))
      (fun ⟨ea, eb⟩ ↦ (congrArg l eb).trans_le (hl.trans_eq (congrArg (fun t ↦ l t + 1) ea.symm)))

/-- Every maximizer is saturated with respect to each missing in-band edge. -/
theorem maximizer_saturated [Finite V] {w r : ℕ}
    (ha : Admissible w d r G) (h : Layered G o l) (hz : l z = d)
    (best : ∀ J : SimpleGraph V, Admissible w d r J → tau J ≤ tau G)
    (hne : u ≠ v) (hn : ¬G.Adj u v) (hl : l u ≤ l v + 1) (hr : l v ≤ l u + 1) :
    ¬(G ⊔ edge u v).CliqueFree r :=
  fun hf ↦
    have inc : G ≤ G ⊔ edge u v := le_sup_left
    have hc := h.connected.mono inc
    have hit : (G ⊔ edge u v).Adj u v :=
      (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩, hne⟩))
    have keep := h.keep_diameter hz ha.2.2.2.2.1 inc (fun _ _ ↦ new_edge_bands h hl hr)
    (Nat.not_lt_of_ge (best _ ⟨ha.1,ha.2.1,ha.2.2.1,hc,keep,hf⟩)) (tau_strict hc inc hit hn)

end Count25
