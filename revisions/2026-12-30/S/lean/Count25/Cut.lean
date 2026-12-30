import Count25.Net

/-! # First singleton decomposition of every actual rooted graph -/

open SimpleGraph
namespace Count25
namespace Net
variable (P : Net)

/-- A genuine singleton BFS level. -/
def Single (i : ℕ) : Prop :=
  ∃ z, P.G.dist P.o z = i ∧ ∀ x, P.G.dist P.o x = i → x = z

def Solid : Prop := ∀ i, 0 < i → i < P.ht → ¬P.Single i

def Atom : Prop := P.Rooted ∧ 0 < P.ht ∧ P.Solid

theorem same_of_join {A B : Net} (g : Glue A.V B.V P.V) (hx : A.z = g.a) (hy : B.o = g.b)
    (eq : g.join A.G B.G = P.G) (a : g.i A.o = P.o) (b : g.j B.z = P.z) :
    (A.join B).Same P :=
  let ⟨e,he,hf⟩ := g.realize (Iso.refl (G := A.G)) (Iso.refl (G := B.G)) A.z B.o hx hy
  have mapE : ∀ x y, P.G.Adj (e x) (e y) ↔ (A.join B).G.Adj x y :=
    fun x y ↦ (iff_of_eq (congrArg (fun G : SimpleGraph P.V ↦ G.Adj (e x) (e y)) eq.symm)).trans
      e.map_adj_iff
  ⟨⟨e.toEquiv,fun {_ _} ↦ mapE _ _⟩, (he A.o).trans a, (hf B.z).trans b⟩

theorem first_solid {A : Net} (f : A.V → P.V)
    (fl : ∀ x, P.G.dist P.o (f x) = A.G.dist A.o x)
    (full : ∀ x, P.G.dist P.o x ≤ A.ht → ∃ y, f y = x)
    (min : ∀ i, 0 < i → i < A.ht → ¬P.Single i) : A.Solid :=
  fun i pos lt ⟨u,hu,only⟩ ↦ min i pos lt
    ⟨f u,(fl u).trans hu,fun x hx ↦
      let ⟨v,hv⟩ := full x (hx.trans_le lt.le)
      have ev := only v ((fl v).symm.trans ((congrArg (P.G.dist P.o) hv).trans hx))
      hv.symm.trans (congrArg f ev)⟩


/-- Expose the very first internal one-point layer. The two marked ends, every edge,
and the entire metric on each side are recovered. -/
theorem at_single (hp : P.Rooted) {i : ℕ} (pos : 0 < i) (lt : i < P.ht)
    (one : P.Single i) (min : ∀ j, 0 < j → j < i → ¬P.Single j) :
    ∃ A B : Net, A.Atom ∧ A.Closed ∧ A.ht = i ∧ B.Rooted ∧ 0 < B.ht ∧
      A.ht + B.ht = P.ht ∧ (A.join B).Same P :=
  let l := P.G.dist P.o
  let ⟨u,hu,only⟩ := one
  have unique : ∀ x, l x = l u → x = u := fun x h ↦ only x (h.trans hu)
  have h := bfs_layered P.conn P.o
  let g := Layered.split l u unique
  have eq := Layered.split_eq l u h unique
  have c := Layered.split_connected l u h unique
  let A : Net := {
    V := Layered.Left l u
    G := P.G.induce {x | l x ≤ l u}
    o := ⟨P.o,dist_self.trans_le (Nat.zero_le _)⟩
    z := ⟨u,le_rfl⟩
    conn := c.1 }
  let B : Net := {
    V := Layered.Right l u
    G := P.G.induce {x | l u ≤ l x}
    o := ⟨u,le_rfl⟩
    z := ⟨P.z,hu.trans_le lt.le⟩
    conn := c.2 }
  have same : (A.join B).Same P := P.same_of_join g rfl rfl eq rfl rfl
  have heights : A.ht + B.ht = P.ht := (A.join_ht B).symm.trans same.ht
  have fl : ∀ x : A.V, l (g.i x) = A.G.dist A.o x :=
    fun x ↦ (congrArg (fun K : SimpleGraph P.V ↦ K.dist P.o (g.i x)) eq.symm).trans
      (g.dist_left A.conn B.conn A.o x)
  have ai : A.ht = i := (fl A.z).symm.trans hu
  have full : ∀ x, l x ≤ A.ht → ∃ y, g.i y = x :=
    fun x hx ↦ ⟨⟨x,hx.trans_eq (fl A.z).symm⟩,rfl⟩
  have root : A.Rooted := fun x ↦ (fl x).symm.trans_le (x.property.trans_eq (fl A.z))
  have solid := P.first_solid (A := A) g.i fl full
    (fun j hj jlt ↦ min j hj (jlt.trans_eq ai))
  have closed : A.Closed := fun x hx ↦
    Subtype.ext (only _ ((fl x).trans (hx.trans ai)))
  have root' : B.Rooted := fun x ↦
    have e : l (g.j x) = A.ht + B.G.dist B.o x :=
      (congrArg (fun K : SimpleGraph P.V ↦ K.dist P.o (g.j x)) eq.symm).trans
        (g.dist_cross A.conn B.conn A.o x)
    Nat.le_of_add_le_add_left (e.symm.trans_le ((hp _).trans_eq heights.symm))
  have bpos : 0 < B.ht := Nat.pos_of_ne_zero fun ez ↦
    lt.ne (ai.symm.trans (((congrArg (A.ht + ·) ez).symm).trans heights))
  ⟨A,B,⟨root,pos.trans_eq ai.symm,solid⟩,closed,ai,root',bpos,heights,same⟩


theorem dichotomy (hp : P.Rooted) (hpos : 0 < P.ht) :
    P.Atom ∨ ∃ A B : Net, A.Atom ∧ A.Closed ∧ B.Rooted ∧ 0 < B.ht ∧
      A.ht + B.ht = P.ht ∧ (A.join B).Same P :=
  letI : DecidablePred (fun i ↦ 0 < i ∧ i < P.ht ∧ P.Single i) :=
    fun _ ↦ Classical.propDecidable _
  (Classical.em (∃ i, 0 < i ∧ i < P.ht ∧ P.Single i)).elim
    (fun h ↦
      let ⟨a,b,c⟩ := Nat.find_spec h
      let ⟨A,B,u,v,_,x,y,z,e⟩ := P.at_single hp a b c
        (fun _ pos lt one ↦ Nat.find_min h lt ⟨pos,lt.trans b,one⟩)
      .inr ⟨A,B,u,v,x,y,z,e⟩)
    (fun h ↦ .inl ⟨hp,hpos,fun i p l s ↦ h ⟨i,p,l,s⟩⟩)

/-- Every rooted graph is handled by one positive atom or by the first atom and a
strictly shorter suffix. This does not require a singleton final layer. -/
theorem atoms_induction (M : Net → Prop) (base : ∀ A, A.Atom → M A)
    (step : ∀ P A B : Net, A.Atom → A.Closed → B.Rooted → 0 < B.ht →
      A.ht + B.ht = P.ht → (A.join B).Same P → M B → M P)
    (hp : P.Rooted) (pos : 0 < P.ht) : M P :=
  Nat.strongRecOn (motive := fun n ↦ ∀ X : Net, X.ht = n → X.Rooted → 0 < X.ht → M X) P.ht
    (fun _ ih X hx root high ↦ (X.dichotomy root high).elim (base X)
      (fun ⟨A,B,ha,c,r,p,e,s⟩ ↦ step X A B ha c r p e s
        (ih B.ht ((Nat.lt_add_of_pos_left ha.2.1).trans_eq (e.trans hx)) B rfl r p)))
    P rfl hp pos

open Finset

theorem single_iff [Fintype P.V] (i : ℕ) :
    P.Single i ↔ width (P.G.dist P.o) i = 1 :=
  ⟨fun ⟨x,hx,only⟩ ↦ card_eq_one.mpr ⟨x,eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,fun y hy ↦ only y (mem_filter.mp hy).2⟩⟩,
    fun h ↦
      let ⟨x,hx⟩ := card_eq_one.mp h
      have a := eq_singleton_iff_unique_mem.mp hx
      ⟨x,(mem_filter.mp a.1).2,fun y hy ↦ a.2 y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩⟩

theorem width_total [Fintype P.V] (hp : P.Rooted) :
    ∑ i ∈ range (P.ht+1), (width (P.G.dist P.o) i - 1) = P.cost :=
  have pos := width_pos P.conn (rfl : P.G.dist P.o P.z = P.ht)
  have one : ∑ _i ∈ range (P.ht+1), (1 : ℕ) = P.ht+1 :=
    (card_eq_sum_ones _).symm.trans (card_range _)
  Nat.add_left_cancel (n := P.ht+1)
    (calc
      _ = (∑ _i ∈ range (P.ht+1), (1 : ℕ)) +
          ∑ i ∈ range (P.ht+1), (width (P.G.dist P.o) i - 1) := congrArg (· + _) one.symm
      _ = ∑ i ∈ range (P.ht+1), (1 + (width (P.G.dist P.o) i - 1)) := sum_add_distrib.symm
      _ = ∑ i ∈ range (P.ht+1), width (P.G.dist P.o) i :=
        sum_congr rfl (fun i hi ↦ Nat.add_sub_of_le (pos i hi))
      _ = _ := (width_sum hp).trans P.size_eq)


theorem thick [Fintype P.V] (h : P.Solid) (i : ℕ) (a : 0 < i) (b : i < P.ht) :
    2 ≤ width (P.G.dist P.o) i :=
  have p := width_pos P.conn (rfl : P.G.dist P.o P.z = P.ht) i
    (mem_range.mpr (Nat.lt_succ_of_lt b))
  have n := mt (P.single_iff i).mpr (h i a b)
  Nat.lt_of_le_of_ne p (Ne.symm n)

theorem ht_bound (h : P.Atom) : P.ht ≤ P.cost + 1 :=
  letI := Fintype.ofFinite P.V
  have inc : Ioo 0 P.ht ⊆ wide (P.G.dist P.o) P.ht :=
    fun {i} hi ↦
      have a := mem_Ioo.mp hi
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt a.2),P.thick h.2.2 i a.1 a.2⟩
  have sm := (Nat.card_Ioo 0 P.ht).symm.trans_le
    ((card_le_card inc).trans (wide_bound (P.width_total h.1)))
  by omega


theorem atom_size (h : P.Atom) : Nat.card P.V ≤ 2*P.cost + 2 :=
  have a := P.size_eq
  have b := P.ht_bound h
  by omega

end Net
end Count25
