import Count25.Layout
import Count25.Cover

/-! # From actual level sizes to the labelled local certificates -/

open SimpleGraph
namespace Count25
namespace Classify

open Net TreeDP Cover Finset

variable {P : Net} {n h a b c d : ℕ} {l : Fin (n+1) → ℕ}

/-- A full list of levels with a bijection to the *actual* vertices. -/
def Profile (P : Net) {n : ℕ} (l : Fin (n+1) → ℕ) (h : ℕ) : Prop :=
  P.ht = h ∧ l 0 = 0 ∧ ∃ e : Fin (n+1) ≃ P.V, ∀ i, P.G.dist P.o (e i) = l i

noncomputable def num (P : Net) [Fintype P.V] (i : ℕ) := width (P.G.dist P.o) i

theorem root_num (P : Net) [Fintype P.V] : num P 0 = 1 :=
  (P.single_iff 0).mp ⟨P.o,dist_self,fun _ e ↦ (P.conn.dist_eq_zero_iff.mp e).symm⟩

theorem above {V : Type} [Fintype V] {l : V → ℕ} (h : ∀ x, l x ≤ d) {i : ℕ} (e : d < i) :
    width l i = 0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Nat.not_lt_of_ge (((mem_filter.mp hx).2).symm.trans_le (h x)) e)

theorem level_match [Fintype P.V] (he : P.ht = h) (hz : l 0 = 0)
    (same : ∀ i, width l i = num P i) : Profile P l h :=
  let fibers (i : ℕ) : {x // l x = i} ≃ {v // P.G.dist P.o v = i} :=
    Fintype.equivOfCardEq
      ((Fintype.card_subtype _).trans ((same i).trans (Fintype.card_subtype _).symm))
  ⟨he,hz,Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

def Size (P : Net) [Fintype P.V] (h a b c d : ℕ) : Prop :=
  P.ht = h ∧ num P 1 = a ∧ num P 2 = b ∧ num P 3 = c ∧ num P 4 = d

theorem identify [Fintype P.V] (hp : P.Rooted) (s : Size P h a b c d)
    (cert : l 0 = 0 ∧ (∀ i, l i ≤ 4) ∧ h ≤ 4 ∧ width l 0 = 1 ∧ width l 1 = a ∧
       width l 2 = b ∧ width l 3 = c ∧ width l 4 = d) : Profile P l h :=
  let ⟨he,u,v,w,x⟩ := s
  let ⟨hz,ub,k,m,p,q,r,t⟩ := cert
  have bound : ∀ y, P.G.dist P.o y ≤ 4 := fun y ↦ (hp y).trans (he.trans_le k)
  level_match he hz (fun i ↦ match i with
    | 0 => m.trans (root_num P).symm
    | 1 => p.trans u.symm
    | 2 => q.trans v.symm
    | 3 => r.trans w.symm
    | 4 => t.trans x.symm
    | j+5 =>
      have big : 4 < j+5 := Nat.le_add_left 5 j
      (above ub big).trans (above bound big).symm)

theorem sum5 (f : ℕ → ℕ) : ∑ i ∈ range 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
  have e : ∀ n, ∑ i ∈ range (n+1), f i = (∑ i ∈ range n, f i) + f n := sum_range_succ f
  have a : ∑ i ∈ range 1, f i = f 0 := sum_range_one f
  (e 4).trans (congrArg (· + f 4) ((e 3).trans (congrArg (· + f 3)
    ((e 2).trans (congrArg (· + f 2) ((e 1).trans (congrArg (· + f 1) a)))))))

theorem small_total [Fintype P.V] (ha : P.Atom) (k : P.cost ≤ 3) :
    num P 1 + num P 2 + num P 3 + num P 4 = P.ht + P.cost :=
  have ub := (P.ht_bound ha).trans (Nat.add_le_add_right k 1)
  have cap : ∀ x, P.G.dist P.o x ≤ 4 := fun x ↦ (ha.1 x).trans ub
  have e : num P 0 + num P 1 + num P 2 + num P 3 + num P 4 = P.ht + 1 + P.cost :=
    (sum5 (num P)).symm.trans ((width_sum cap).trans P.size_eq)
  have z := root_num P
  by omega


theorem shape_at [Fintype P.V] (ha : P.Atom) (i : ℕ) (pos : 0 < i) :
    (i < P.ht ∧ 2 ≤ num P i) ∨ (i = P.ht ∧ 1 ≤ num P i) ∨ (P.ht < i ∧ num P i = 0) :=
  (lt_trichotomy i P.ht).elim (fun e ↦ .inl ⟨e,P.thick ha.2.2 i pos e⟩)
    (fun h ↦ .inr (h.imp
      (fun e ↦ ⟨e,width_pos P.conn (rfl : P.G.dist P.o P.z = P.ht) i
        (mem_range.mpr (Nat.lt_succ_of_le e.le))⟩)
      (fun e ↦ ⟨e,above ha.1 e⟩)))

/-- The labelling transports *all* adjacencies by a graph comap. -/
theorem transport {r : ℕ} (p : Profile P l h) (hf : P.G.CliqueFree r) :
    ∃ G : SimpleGraph (Fin (n+1)), Layered G 0 l ∧ G.CliqueFree r ∧
      ∃ f : G ≃g P.G, f 0 = P.o ∧ ∀ i, P.G.dist P.o (f i) = l i :=
  let ⟨_,z,e,u⟩ := p
  let G := P.G.comap e
  let f := Iso.comap e P.G
  have root : e 0 = P.o := (P.conn.dist_eq_zero_iff.mp ((u 0).trans z)).symm
  have hc : G.Connected := f.connected_iff.mpr P.conn
  have eq : G.dist 0 = l := funext fun i ↦
    (metric_iso f hc 0 i).symm.trans
      ((congrArg (fun t ↦ P.G.dist t (e i)) root).trans (u i))
  ⟨G,(congrArg (Layered G 0) eq).mp (bfs_layered hc 0),hf.comap f.isContained,f,root,u⟩

abbrev GraphList (n : ℕ) := List (List (Fin (n+1) × Fin (n+1)))

/-- A graph from an explicit labelled list, with both ends prescribed. -/
def Hit {n : ℕ} (W : GraphList n) (P : Net) :=
  ∃ E ∈ W, ∃ f : graph E ≃g P.G, f 0 = P.o ∧ f (Fin.last n) = P.z

def Limit (P : Net) (t : ℕ) (R : Net → Prop) : Prop :=
  tau P.G ≤ t ∧ (tau P.G = t → R P)

theorem profile_bound {r t : ℕ} {W : GraphList n}
    (p : Profile P l h) (hf : P.G.CliqueFree r)
    (upper : ∀ G, Layered G 0 l → G.CliqueFree r → Bound G t (Winners W)) :
    tau P.G ≤ t :=
  let ⟨G,a,b,f,_,_⟩ := transport p hf
  (tau_iso f).symm.trans_le (upper G a b).1

theorem profile_limit {r t : ℕ} {W : GraphList n}
    (p : Profile P l h) (hf : P.G.CliqueFree r)
    (upper : ∀ G, Layered G 0 l → G.CliqueFree r → Bound G t (Winners W))
    (last : ∀ i, l i = h → i = Fin.last n) :
    Limit P t (Hit W) :=
  let ⟨G,a,b,f,root,levels⟩ := transport p hf
  have endv : f (Fin.last n) = P.z :=
    let ⟨j,hj⟩ := f.surjective P.z
    have e : l j = h :=
      (levels j).symm.trans ((congrArg (P.G.dist P.o) hj).trans p.1)
    (congrArg f (last j e).symm).trans hj
  ⟨(tau_iso f).symm.trans_le (upper G a b).1,fun e ↦
    let ⟨E,m,g⟩ := (upper G a b).2 ((tau_iso f).trans e)
    have tr : ∀ {x y}, P.G.Adj (f x) (f y) ↔ (graph E).Adj x y :=
      fun {x y} ↦ f.map_adj_iff.trans (iff_of_eq
        (congrArg (fun J : SimpleGraph (Fin (n+1)) ↦ J.Adj x y) g))
    ⟨E,m,⟨f.toEquiv,tr⟩,root,endv⟩⟩

theorem hit_count {t : ℕ} {W : GraphList n} (hc : AllCount t W) (x : Hit W P) :
    tau P.G = t :=
  let ⟨_,m,f,_,_⟩ := x
  (tau_iso f).symm.trans (Cover.of_list hc m)


theorem num_lt [Fintype P.V] (ha : P.Atom) (k : P.cost ≤ 3) (i : ℕ) :
    num P i < 5 :=
  (le_or_gt i P.ht).elim
    (fun le ↦
      have mem := mem_range.mpr (Nat.lt_succ_of_le le)
      have t : num P i - 1 ≤ P.cost :=
        (single_le_sum (f := fun j ↦ num P j - 1) (fun _ _ ↦ Nat.zero_le _) mem).trans_eq
          (P.width_total ha.1)
      by omega)
    (fun lt ↦ (above ha.1 lt).trans_lt (Nat.zero_lt_succ 4))

abbrev levelSpec (h i x : ℕ) : Prop :=
  (i < h ∧ 2 ≤ x) ∨ (i = h ∧ 1 ≤ x) ∨ (h < i ∧ x = 0)

abbrev Conditions (w h a b c d : ℕ) : Prop :=
  0 < h ∧ h ≤ w+1 ∧ levelSpec h 1 a ∧ levelSpec h 2 b ∧ levelSpec h 3 c ∧ levelSpec h 4 d

theorem finite_profiles [Fintype P.V] {w : ℕ} (ha : P.Atom) (k : P.cost = w) (kw : w ≤ 3)
    (test : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (chk : ∀ a b c d : Fin 5,
      let h := (a.val + b.val + c.val + d.val) - w
      Conditions w h a.val b.val c.val d.val →
        test h a.val b.val c.val d.val) :
    test P.ht (num P 1) (num P 2) (num P 3) (num P 4) :=
  let f (i : ℕ) : Fin 5 := ⟨num P i,num_lt ha (k.trans_le kw) i⟩
  have t : Conditions w P.ht (num P 1) (num P 2) (num P 3) (num P 4) :=
    ⟨ha.2.1,(P.ht_bound ha).trans_eq (congrArg Nat.succ k),
      shape_at ha 1 (of_decide_eq_true rfl),shape_at ha 2 (of_decide_eq_true rfl),
      shape_at ha 3 (of_decide_eq_true rfl),shape_at ha 4 (of_decide_eq_true rfl)⟩
  have he : num P 1 + num P 2 + num P 3 + num P 4 - w = P.ht :=
    (congrArg (· - w) ((small_total ha (k.trans_le kw)).trans (congrArg (P.ht + ·) k))).trans
      (Nat.add_sub_cancel _ _)
  have s := chk (f 1) (f 2) (f 3) (f 4)
  ((congrArg (fun i ↦ Conditions w i (num P 1) (num P 2) (num P 3) (num P 4) →
     test i (num P 1) (num P 2) (num P 3) (num P 4)) he).mp s) t

end Classify
end Count25
