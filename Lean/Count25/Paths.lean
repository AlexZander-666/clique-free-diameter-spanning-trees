import Count25.Cut
import Count25.Enumerate

/-! # Zero-length interfaces and strings of compulsory bridges -/

open SimpleGraph
namespace Count25
namespace Net

open TreeDP

def point : Net where
  V := Fin 1
  G := ⊥
  o := 0
  z := 0
  conn := Connected.of_subsingleton

local instance : Subsingleton point.V := inferInstanceAs (Subsingleton (Fin 1))

theorem pt_ht : point.ht = 0 := dist_self
theorem pt_cost : point.cost = 0 :=
  (congrArg₂ Nat.sub (Nat.card_fin 1) (congrArg Nat.succ pt_ht)).trans rfl

theorem pt_rooted : point.Rooted := fun x ↦
  (congrArg (point.G.dist point.o) (Fin.eq_zero x)).le

theorem pt_good (q d : ℕ) : point.Good q d :=
  have zero : ∀ x y, point.G.dist x y = 0 :=
    fun x y ↦ (congrArg (point.G.dist x) (Subsingleton.elim y x)).trans dist_self
  ⟨fun x y ↦ (zero x y).trans_le (Nat.zero_le _),
   fun x ↦ (zero x _).trans_le (Nat.zero_le _)⟩

theorem pt_free {r : ℕ} (h : 2 ≤ r) : point.G.CliqueFree r :=
  cliqueFree_bot h

theorem pt_trees : tau point.G = 1 :=
  (eval_correct (n := 0) [] rfl).trans rfl

def ptGlue (P : Net) : Glue P.V point.V P.V where
  i := Function.Embedding.refl _
  j := ⟨fun _ ↦ P.z,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  a := P.z
  b := point.o
  meet := rfl
  cover x := Or.inl ⟨x,rfl⟩
  p := id
  q := fun _ ↦ point.o
  pi _ := rfl
  pj _ := rfl
  qi _ := rfl
  qj _ := Subsingleton.elim _ _

theorem join_pt (P : Net) : (P.join point).Same P :=
  have eq : P.ptGlue.join P.G point.G = P.G :=
    le_antisymm (fun {_ _} e ↦ ((P.ptGlue.adj_iff _ _).mp e).elim
      (fun ⟨_,_,h,a,b⟩ ↦ (congrArg₂ P.G.Adj a b).mp h)
      (fun ⟨_,_,h,_,_⟩ ↦ False.elim h))
      (fun {_ _} e ↦ (P.ptGlue.adj_iff _ _).mpr (.inl ⟨_,_,e,rfl,rfl⟩))
  P.same_of_join P.ptGlue rfl rfl eq rfl rfl

def linkEdges : List (Fin 2 × Fin 2) := [(0,1)]

theorem link_adj : (graph linkEdges).Adj 0 1 :=
  (sup_adj _ _ _ _).mpr (.inl ((edge_adj _ _ _ _).mpr
    ⟨.inl ⟨rfl,rfl⟩,of_decide_eq_true rfl⟩))

theorem link_layered : Layered (graph linkEdges) 0 Fin.val :=
  ⟨rfl,fun _ h ↦ Fin.ext h.symm,
    fun _ b _ ↦ Nat.le_trans (Nat.le_of_lt_succ b.isLt) (Nat.succ_le_succ (Nat.zero_le _)),
    Fin.forall_fin_two.mpr ⟨fun h ↦ (Nat.lt_irrefl _ h).elim,
      fun _ ↦ ⟨0,link_adj,rfl⟩⟩⟩

def link : Net where
  V := Fin 2
  G := graph linkEdges
  o := 0
  z := 1
  conn := link_layered.connected

theorem link_ht : link.ht = 1 := dist_eq_one_iff_adj.mpr link_adj

theorem link_cost : link.cost = 0 :=
  (congrArg₂ Nat.sub (Nat.card_fin 2) (congrArg Nat.succ link_ht)).trans rfl

theorem link_rooted : link.Rooted := fun x ↦
  (link_layered.dist x).trans_le ((Nat.le_of_lt_succ x.isLt).trans_eq link_ht.symm)

theorem link_closed : link.Closed := fun x h ↦
  Fin.ext ((link_layered.dist x).symm.trans (h.trans link_ht))

theorem link_good (q d : ℕ) (pos : 0 < d) : link.Good q d :=
  have a : ∀ x y, link.G.dist x y ≤ 1 := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨dist_self.trans_le (Nat.zero_le _),link_ht.le⟩,
     Fin.forall_fin_two.mpr ⟨(dist_comm.trans link_ht).le,dist_self.trans_le (Nat.zero_le _)⟩⟩
  ⟨fun x y ↦ (a x y).trans pos,fun x ↦
    (a x _).trans (link_ht.symm.trans_le (Nat.le_add_left _ q))⟩

theorem link_free {r : ℕ} (hr : 2 < r) : link.G.CliqueFree r :=
  cliqueFree_of_card_lt (α := Fin 2) ((Fintype.card_fin 2).trans_lt hr)

theorem link_trees : tau link.G = 1 := (eval_correct linkEdges rfl).trans rfl


theorem atom_zero (P : Net) (a : P.Atom) (c : P.cost = 0) : link.Same P :=
  have h : P.ht = 1 :=
    le_antisymm ((P.ht_bound a).trans_eq (congrArg Nat.succ c)) a.2.1
  have size : Nat.card P.V = 2 :=
    P.size_eq.trans ((congrArg₂ Nat.add (congrArg Nat.succ h) c).trans rfl)
  have e : P.G.Adj P.o P.z := dist_eq_one_iff_adj.mp h
  let f : Fin 2 → P.V := Fin.cons P.o (fun _ ↦ P.z)
  have inj : ∀ i j : Fin 2, f i = f j → i = j :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl,fun t ↦ (e.ne t).elim⟩,
       Fin.forall_fin_two.mpr ⟨fun t ↦ (e.ne t.symm).elim,fun _ ↦ rfl⟩⟩
  let m := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ ↦ inj _ _,(Nat.card_fin _).trans size.symm⟩)
  have same : ∀ i j : Fin 2, P.G.Adj (m i) (m j) ↔ link.G.Adj i j :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨⟨fun t ↦ (t.ne rfl).elim,fun t ↦ (t.ne rfl).elim⟩,
         ⟨fun _ ↦ link_adj,fun _ ↦ e⟩⟩,
       Fin.forall_fin_two.mpr ⟨⟨fun _ ↦ link_adj.symm,fun _ ↦ e.symm⟩,
         ⟨fun t ↦ (t.ne rfl).elim,fun t ↦ (t.ne rfl).elim⟩⟩⟩
  ⟨⟨m,fun {_ _} ↦ same _ _⟩,rfl,rfl⟩

noncomputable def extend (P : Net) : ℕ → Net
  | 0 => P
  | k+1 => link.join (P.extend k)

variable (P : Net)

theorem ext_root (hr : P.Rooted) (k : ℕ) : (P.extend k).Rooted :=
  match k with
  | 0 => hr
  | t+1 => link.join_rooted _ link_rooted (ext_root hr t)

theorem ext_ht (k : ℕ) : (P.extend k).ht = k + P.ht :=
  match k with
  | 0 => (Nat.zero_add _).symm
  | t+1 => (link.join_ht (P.extend t)).trans
    ((congrArg₂ Nat.add link_ht (ext_ht t)).trans
      ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + P.ht) (Nat.add_comm _ _))))

theorem ext_cost (k : ℕ) : (P.extend k).cost = P.cost :=
  match k with
  | 0 => rfl
  | t+1 => (link.join_cost (P.extend t)).trans
    ((congrArg₂ Nat.add link_cost (ext_cost t)).trans (Nat.zero_add _))

theorem ext_trees (k : ℕ) : tau (P.extend k).G = tau P.G :=
  match k with
  | 0 => rfl
  | t+1 => (link.join_trees (P.extend t)).trans
    ((congrArg₂ Nat.mul link_trees (ext_trees t)).trans (Nat.one_mul _))

theorem ext_free {r : ℕ} (hr : 2 < r) (k : ℕ) :
    (P.extend k).G.CliqueFree r ↔ P.G.CliqueFree r :=
  match k with
  | 0 => Iff.rfl
  | t+1 => (link.join_free (P.extend t) (Nat.lt_trans (Nat.lt_succ_self 1) hr)).trans
    ((and_iff_right (link_free hr)).trans (ext_free hr t))


theorem ext_good (hp : P.Rooted) (k q d : ℕ) (h : q + (P.extend k).ht ≤ d) :
    (P.extend k).Good q d ↔ P.Good (q + k) d :=
  match k with
  | 0 => Iff.rfl
  | t+1 =>
    let A := P.extend t
    have a : q + (P.extend (t+1)).ht = q + link.ht + A.ht :=
      (congrArg (q + ·) (link.join_ht A)).trans (Nat.add_assoc _ _ _).symm
    have pos : 0 < d :=
      (link_ht.symm.trans_le ((Nat.le_add_left _ q).trans (Nat.le_add_right _ A.ht))).trans
        (a.symm.trans_le h)
    have eq : q + link.ht + t = q + (t+1) :=
      (Nat.add_assoc _ _ _).trans
        (congrArg (q + ·) ((congrArg (· + t) link_ht).trans (Nat.add_comm _ _)))
    (link.join_good A h (P.ext_root hp t)).trans
      ((and_iff_right (link_good q d pos)).trans
        ((ext_good hp t (q + link.ht) d (a.symm.trans_le h)).trans
          (iff_of_eq (congrArg (fun z ↦ P.Good z d) eq))))

theorem ext_same (Q : Net) (e : P.Same Q) (k : ℕ) : (P.extend k).Same (Q.extend k) :=
  match k with
  | 0 => e
  | t+1 => link.join_same _ _ _ link.refl (ext_same Q e t)

theorem ext_advance (n : ℕ) : P.extend (n+1) = link.join (P.extend n) := rfl

end Net
end Count25
