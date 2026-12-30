import Tile

namespace Bridge.Freq
open SimpleGraph Count25 Count25.TreeDP Count25.Classify Count25.Cover
variable {n k b r : ℕ} {l : Fin (n+1) → ℕ}
abbrev V (n : ℕ) := Fin (n+1)
abbrev Entry (n : ℕ) := EdgeList n × EdgeList n
def Legal (l : V n → ℕ) (r : ℕ) (G : SimpleGraph (V n)) :=
  Layered G 0 l ∧ G.CliqueFree r
def Maximal (l : V n → ℕ) (r : ℕ) (G : SimpleGraph (V n)) :=
  Legal l r G ∧ ∀ H, Legal l r H → G ≤ H → G = H

/-- On each two-layer window use an independent colouring. -/
abbrev Data (l : V n → ℕ) (U : EdgeList n) (a : Entry n) (color : ℕ → V n → Fin k) :=
  l 0 = 0 ∧ (∀ i, l i = 0 → 0 = i) ∧
  (∀ v, 0 < l v → ∃ u, l u+1 = l v ∧ (u,v) ∈ a.1) ∧
  (∀ e ∈ a.1, l e.2 ≤ l e.1+1 ∧ l e.1 ≤ l e.2+1 ∧
    color (l e.1) e.1 ≠ color (l e.1) e.2 ∧
    (l e.1 = l e.2 → color (l e.1-1) e.1 ≠ color (l e.1-1) e.2) ∧ l e.1 ≤ l e.2) ∧
  (∀ e ∈ a.2, e.1 ≠ e.2 ∧ e ∈ U ∧ e ∉ a.1 ∧ (e.2,e.1) ∉ a.1) ∧
  (∀ e ∈ U, e ∈ a.1 ∨ e ∈ a.2)

def Sound (l : V n → ℕ) (r : ℕ) (U : EdgeList n) (a : Entry n) :=
  Legal l r (graph a.1) ∧ (∀ e ∈ a.2, e ∈ U ∧ ¬ (graph a.1).Adj e.1 e.2) ∧
  ∀ e ∈ U, e.1 ≠ e.2 → e ∉ a.2 → (graph a.1).Adj e.1 e.2

theorem check {a : Entry n} {U : EdgeList n} (c : ℕ → V n → Fin k)
    (hk : k < r) (h : Data l U a c) : Sound l r U a := by
  obtain ⟨z,u,prev,ed,miss,tot⟩ := h
  have lay : Layered (graph a.1) 0 l :=
    ⟨z,u,fun _ _ h => test_edges (p := fun i j => l j ≤ l i+1)
      (fun i j m => ⟨(ed (i,j) m).1,(ed (i,j) m).2.1⟩) h,
      fun v hv => let ⟨w,e,m⟩ := prev v hv
                  ⟨w,listed_adj (fun h => Nat.succ_ne_self _ (e.trans (congrArg l h.symm))) m,e⟩⟩
  refine ⟨⟨lay,?_⟩,?_,fun e m ne absent => listed_adj ne ((tot e m).resolve_right absent)⟩
  · intro S hs
    obtain ⟨i,hi,low⟩ := Finset.exists_min_image S l
      (Finset.card_pos.mp (hs.card_eq.symm ▸ Nat.zero_lt_of_lt hk))
    have win (x) (a' : x ∈ S) : l i ≤ l x ∧ l x ≤ l i+1 :=
      ⟨low _ a',if e : i = x then by rw [e]; omega else lay.band (hs.isClique hi a' e)⟩
    have diff (x y) (hx : x ∈ S) (hy : y ∈ S) (m : (x,y) ∈ a.1) : c (l i) x ≠ c (l i) y := by
      obtain ⟨_,_,p,q,s⟩ := ed (x,y) m
      change l x ≤ l y at s
      have wx := win x hx
      have wy := win y hy
      by_cases e : l i = l x
      · rw [e]; exact p
      rw [show l i = l x-1 by omega]
      exact q (show l x = l y by omega)
    have inj : Set.InjOn (c (l i)) ↑S := by
      intro x hx y hy eq
      by_contra ne
      rcases (listed.mp (hs.isClique hx hy ne)).2 with m|m
      · exact diff x y hx hy m eq
      · exact diff y x hy hx m eq.symm
    have le := (Finset.card_image_of_injOn inj).symm.trans_le (Finset.card_le_univ _)
    rw [hs.card_eq,Fintype.card_fin] at le
    exact Nat.not_le_of_gt hk le
  · intro e m
    obtain ⟨_,p,q,s⟩ := miss e m
    exact ⟨p,fun h => (listed.mp h).2.elim q s⟩

abbrev Diff (a b : Entry n) := ∃ e ∈ a.2, e ∉ b.2
abbrev Apart (a b : Entry n) := Diff a b ∧ Diff b a

theorem incomparable {a b : Entry n} {U : EdgeList n} (ha : Sound l r U a)
    (hb : Sound l r U b) (ord : ∀ e ∈ U, e.1 ≠ e.2) (p : Diff a b) :
    ¬graph b.1 ≤ graph a.1 :=
  let ⟨e,m,f⟩ := p
  let ⟨u,y⟩ := ha.2.1 e m
  fun h => y (h (hb.2.2 e u (ord e u) f))

def Tops (l : V n → ℕ) (r : ℕ) (C : GraphList n) :=
  ∀ G, Layered G 0 l → G.CliqueFree r → ∃ E ∈ C, G ≤ graph E

def Quality (l : V n → ℕ) (r : ℕ) (U : EdgeList n) (C : List (Entry n)) :=
  (∀ a ∈ C, Sound l r U a) ∧ C.Pairwise Apart ∧ (∀ e ∈ U, e.1 ≠ e.2)

theorem cover {C : List (Entry n)} {U : EdgeList n} (h : Quality l r U C)
    (t : Tops l r (C.map Prod.fst)) :
    (∀ G, Maximal l r G ↔ Winners (C.map Prod.fst) G) ∧
    ((C.map Prod.fst).map graph).Nodup := by
  obtain ⟨s,p,o⟩ := h
  have anti : (C.map Prod.fst).Pairwise (fun E F => ¬graph E ≤ graph F ∧ ¬graph F ≤ graph E) :=
    List.pairwise_map.mpr (p.imp_of_mem fun u v a =>
      ⟨incomparable (s _ v) (s _ u) o a.2,incomparable (s _ u) (s _ v) o a.1⟩)
  have legal (E) (m : E ∈ C.map Prod.fst) : Legal l r (graph E) := by
    obtain ⟨a,v,rfl⟩ := List.mem_map.mp m
    exact (s _ v).1
  refine ⟨fun G => ⟨?_,?_⟩,List.pairwise_map.mpr (anti.imp fun h e => h.1 (le_of_eq e))⟩
  · rintro ⟨⟨x,y⟩,m⟩
    obtain ⟨E,e,g⟩ := t _ x y
    exact ⟨E,e,m _ (legal _ e) g⟩
  · rintro ⟨E,e,rfl⟩
    refine ⟨legal _ e,?_⟩
    rintro H ⟨a,y⟩ g
    obtain ⟨F,f,k⟩ := t _ a y
    have rel : ∀ ⦃X⦄, X ∈ C.map Prod.fst → ∀ ⦃Y⦄, Y ∈ C.map Prod.fst →
        graph X ≤ graph Y → graph X = graph Y :=
      List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl)
        (anti.imp fun p h => (p.1 h).elim) (anti.imp fun p h => (p.2 h).elim)
    exact le_antisymm g (k.trans_eq (rel e f (g.trans k)).symm)
end Bridge.Freq
