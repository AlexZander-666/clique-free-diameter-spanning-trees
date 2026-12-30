import Count25.Layers
import Count25.Lengths

/-! # Width budget of actual BFS layers -/

open SimpleGraph Finset
namespace Count25
variable {V : Type} [Fintype V] {G : SimpleGraph V} {o z : V} {l : V → ℕ} {d w : ℕ}

/-- Number of vertices at a given level. -/
def width (l : V → ℕ) (i : ℕ) : ℕ := (univ.filter fun v ↦ l v = i).card

/-- The set of nonsingleton levels of a rooted graph. -/
def wide (l : V → ℕ) (d : ℕ) : Finset ℕ := (range (d+1)).filter fun i ↦ 2 ≤ width l i

theorem width_sum (h : ∀ x, l x ≤ d) :
    ∑ i ∈ range (d+1), width l i = Nat.card V :=
  calc
    _ = (univ.filter fun x ↦ l x ∈ range (d+1)).card :=
      sum_card_fiberwise_eq_card_filter univ (range (d+1)) l
    _ = (univ : Finset V).card := congrArg Finset.card
      (filter_true_of_mem fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le (h x)))
    _ = _ := card_univ.trans Nat.card_eq_fintype_card.symm

theorem width_pos (hc : G.Connected) (hz : G.dist o z = d) :
    ∀ i ∈ range (d+1), 0 < width (G.dist o) i :=
  fun i hi ↦
    let ⟨u, hu⟩ := level_exists hc hz i (Nat.le_of_lt_succ (mem_range.mp hi))
    card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

/-- Total layer excess, established on the original graph. -/
theorem excess_sum (hc : G.Connected) (hz : G.dist o z = d)
    (hd : G.diam = d) (hn : Nat.card V = d + 1 + w) :
    ∑ i ∈ range (d+1), (width (G.dist o) i - 1) = w :=
  have : Nonempty V := ⟨o⟩
  have ub : ∀ x, G.dist o x ≤ d :=
    fun _ ↦ (dist_le_diam (connected_iff_ediam_ne_top.mp hc)).trans_eq hd
  have one : ∑ _i ∈ range (d+1), (1 : ℕ) = d+1 :=
    (card_eq_sum_ones _).symm.trans (card_range _)
  Nat.add_left_cancel (n := d+1)
    (calc
      _ = (∑ _i ∈ range (d+1), (1 : ℕ)) +
          ∑ i ∈ range (d+1), (width (G.dist o) i - 1) := congrArg (· + _) one.symm
      _ = ∑ i ∈ range (d+1), (1 + (width (G.dist o) i - 1)) := sum_add_distrib.symm
      _ = ∑ i ∈ range (d+1), width (G.dist o) i :=
        sum_congr rfl (fun i hi ↦ Nat.add_sub_of_le (width_pos hc hz i hi))
      _ = _ := (width_sum ub).trans hn)


theorem excess_subset (he : ∑ i ∈ range (d+1), (width l i - 1) = w)
    {s : Finset ℕ} (hs : s ⊆ range (d+1)) :
    ∑ i ∈ s, (width l i - 1) ≤ w :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.zero_le _)).trans_eq he

theorem wide_bound (he : ∑ i ∈ range (d+1), (width l i - 1) = w) :
    (wide l d).card ≤ w :=
  calc
    _ = ∑ _i ∈ wide l d, (1 : ℕ) := card_eq_sum_ones _
    _ ≤ ∑ i ∈ wide l d, (width l i - 1) :=
      sum_le_sum fun _i hi ↦ Nat.le_sub_of_add_le (mem_filter.mp hi).2
    _ ≤ w := excess_subset he (filter_subset _ _)

/-- The retained levels: all heavy levels, their immediate neighbours, and both endpoints. -/
def retained (l : V → ℕ) (d : ℕ) : Finset ℕ :=
  let W := wide l d
  (W ∪ W.image Nat.pred ∪ W.image Nat.succ ∪ {0,d}) ∩ range (d+1)

theorem retained_card (he : ∑ i ∈ range (d+1), (width l i - 1) = w) :
    (retained l d).card ≤ 3*w+2 :=
  let W := wide l d
  let U := W ∪ W.image Nat.pred ∪ W.image Nat.succ
  have h0 : W.card ≤ w := wide_bound he
  have hp : (W.image Nat.pred).card ≤ w := card_image_le.trans h0
  have hs : (W.image Nat.succ).card ≤ w := card_image_le.trans h0
  have h2 : ({0,d} : Finset ℕ).card ≤ 2 :=
    (card_insert_le _ _).trans_eq (congrArg Nat.succ (card_singleton _))
  have h1 : U.card ≤ w + w + w :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h0 hp)) hs)
  have tall := (card_union_le U {0,d}).trans (Nat.add_le_add h1 h2)
  have hcut : (retained l d).card ≤ w+w+w+2 :=
    (card_le_card inter_subset_left).trans tall
  by omega


theorem vertices_bound (he : ∑ i ∈ range (d+1), (width l i - 1) = w)
    (hp : ∀ i ∈ range (d+1), 0 < width l i) {s : Finset ℕ} (hs : s ⊆ range (d+1)) :
    (univ.filter fun x ↦ l x ∈ s).card ≤ w+s.card :=
  calc
    _ = ∑ i ∈ s, width l i := (sum_card_fiberwise_eq_card_filter univ s l).symm
    _ = ∑ i ∈ s, (width l i - 1 + 1) :=
      sum_congr rfl (fun i hi ↦ (Nat.sub_add_cancel (hp i (hs hi))).symm)
    _ = (∑ i ∈ s, (width l i - 1)) + ∑ _i ∈ s, (1:ℕ) := sum_add_distrib
    _ ≤ _ := Nat.add_le_add (excess_subset he hs) (card_eq_sum_ones _).symm.le

/-- At most 4w+2 original vertices are retained, including a possibly wide last layer. -/
theorem bfs_retained_bound (hc : G.Connected) (hz : G.dist o z = d)
    (hd : G.diam = d) (hn : Nat.card V = d + 1 + w) :
    (univ.filter fun x ↦ G.dist o x ∈ retained (G.dist o) d).card ≤ 4*w+2 :=
  have he := excess_sum hc hz hd hn
  have h := vertices_bound he (width_pos hc hz) (s := retained (G.dist o) d) inter_subset_right
  have hb := retained_card he
  by omega


omit [Fintype V] in
/-- A clique sits in a single consecutive pair of levels. -/
theorem clique_in_band (h : Layered G o l) {S : Finset V} (hS : G.IsClique S)
    (ne : S.Nonempty) : ∃ k, ∀ v ∈ S, l v = k ∨ l v = k+1 :=
  let ⟨u,hu,hm⟩ := exists_min_image S l ne
  ⟨l u, fun v hv ↦
    have h0 := hm v hv
    have h1 : l v ≤ l u + 1 :=
      (Classical.em (u = v)).elim
        (fun e ↦ (congrArg l e).symm.trans_le (Nat.le_succ _))
        (fun e ↦ h.band (hS hu hv e))
    by omega⟩


/-- For large r the clique restriction is vacuous, with the sharp threshold w+3. -/
theorem clique_free_large {r : ℕ} (hc : G.Connected) (hz : G.dist o z = d)
    (hd : G.diam = d) (hn : Nat.card V = d + 1 + w) (hr : w+3 ≤ r) :
    G.CliqueFree r :=
  have : Nonempty V := ⟨o⟩
  fun S hS ↦
    have hpos : 0 < S.card :=
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ (w+2)) hr).trans_eq hS.card_eq.symm
    let ⟨k,hk⟩ := clique_in_band (bfs_layered hc o) hS.isClique (card_pos.mp hpos)
    let J := ({k,k+1} : Finset ℕ) ∩ range (d+1)
    have sub : S ⊆ (univ.filter fun x ↦ G.dist o x ∈ J) :=
      fun {x} hx ↦
        have h0 : G.dist o x ≤ d := (dist_le_diam (connected_iff_ediam_ne_top.mp hc)).trans_eq hd
        mem_filter.mpr ⟨mem_univ x,mem_inter.mpr
          ⟨mem_insert.mpr ((hk x hx).imp_right mem_singleton.mpr),mem_range.mpr (Nat.lt_succ_of_le h0)⟩⟩
    have hj : J.card ≤ 2 := (card_le_card inter_subset_left).trans
      ((card_insert_le _ _).trans_eq (congrArg Nat.succ (card_singleton _)))
    have hle : r ≤ w+2 := hS.card_eq.symm.trans_le ((card_le_card sub).trans
      ((vertices_bound (excess_sum hc hz hd hn) (width_pos hc hz) inter_subset_right).trans
        (Nat.add_le_add_left hj w)))
    Nat.not_succ_le_self (w+2) (hr.trans hle)

end Count25
