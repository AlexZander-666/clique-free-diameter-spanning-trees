import Count25.Profile

/-! # Actual legality of each equality pattern, with full adjacent bands -/

open SimpleGraph
namespace Count25
namespace Classify

open Net TreeDP Cover
variable {V : Type} {G : SimpleGraph V} {o : V} {l : V → ℕ} {n h w r t : ℕ}

def Consecutive (G : SimpleGraph V) (l : V → ℕ) := ∀ x y, l x + 1 = l y → G.Adj x y

theorem between (a : Layered G o l) (full : Consecutive G l) (x y : V) (lt : l x < l y) :
    G.dist x y + l x ≤ l y :=
  Nat.strongRecOn (motive := fun m ↦ ∀ v, l v = m → l x < l v → G.dist x v + l x ≤ l v)
    (l y) (fun _ ih v hv less ↦
      (eq_or_lt_of_le less).elim
        (fun e ↦ (congrArg (· + l x) (dist_eq_one_iff_adj.mpr (full x v e))).trans_le
          ((Nat.add_comm _ _).trans e).le)
        (fun gap ↦
          let ⟨u,hu,eu⟩ := a.prev v (Nat.lt_of_le_of_lt (Nat.zero_le _) less)
          have xu : l x < l u := Nat.lt_of_succ_lt_succ (gap.trans_eq eu.symm)
          have lu := ih (l u) (eu.trans hv).le u rfl xu
          have e : G.dist x v ≤ G.dist x u + 1 :=
            (a.connected.dist_triangle (v := u)).trans_eq
              (congrArg (G.dist x u + ·) (dist_eq_one_iff_adj.mpr hu))
          (Nat.add_le_add_right e _).trans ((Nat.add_right_comm _ 1 _).trans_le
            ((Nat.add_le_add_right lu 1).trans_eq eu))))
    y rfl lt

theorem within (a : Layered G o l) (full : Consecutive G l) (x y : V) (eq : l x = l y) :
    G.dist x y ≤ 2 :=
  if zero : l x = 0 then
    have e := (a.unique x zero).symm.trans (a.unique y (eq.symm.trans zero))
    ((congrArg (G.dist x) e.symm).trans dist_self).trans_le (Nat.zero_le _)
  else
    let ⟨v,hv,he⟩ := a.prev x (Nat.pos_of_ne_zero zero)
    (a.connected.dist_triangle (v := v)).trans_eq
      (congrArg₂ Nat.add (dist_eq_one_iff_adj.mpr hv.symm)
        (dist_eq_one_iff_adj.mpr (full v y (he.trans eq))))

theorem across (a : Layered G o l) (full : Consecutive G l) (ub : ∀ v, l v ≤ h)
    (hh : 2 ≤ h) (x y : V) : G.dist x y ≤ h :=
  have f : ∀ u v, l u < l v → G.dist u v ≤ h := fun u v lt ↦
    (Nat.le_add_right _ _).trans ((between a full u v lt).trans (ub v))
  (lt_trichotomy (l x) (l y)).elim (f x y) fun cases ↦ cases.elim
    (fun eq ↦ (within a full x y eq).trans hh)
    (fun lt ↦ dist_comm.trans_le (f y x lt))

/-- A winning block is safe at every nonnegative prefix and for every cap above its span. -/
structure Standard (P : Net) (h w r t : ℕ) : Prop where
  ht : P.ht = h
  cost : P.cost = w
  rooted : P.Rooted
  closed : P.Closed
  free : P.G.CliqueFree r
  small : P.Small h
  count : tau P.G = t

variable {A B : Net}

theorem Standard.map (s : Standard A h w r t) (iso : A.Same B) : Standard B h w r t :=
  let ⟨e,_,_⟩ := iso
  ⟨iso.ht.symm.trans s.ht,iso.cost.symm.trans s.cost,iso.rooted s.rooted,
   iso.closed s.closed,iso.free s.free,fun x y ↦
     (metric_iso e.symm B.conn x y).symm.trans_le (s.small _ _),
   iso.trees.symm.trans s.count⟩

theorem Standard.relax {r' : ℕ} (s : Standard A h w r t) (hr : r ≤ r') :
    Standard A h w r' t :=
  ⟨s.ht,s.cost,s.rooted,s.closed,s.free.mono hr,s.small,s.count⟩

theorem Standard.good {d : ℕ} (s : Standard A h w r t) (q : ℕ) (cap : h ≤ d) :
    A.Good q d :=
  ⟨fun x y ↦ (s.small x y).trans cap, fun x ↦ (s.small x A.z).trans
    (s.ht.symm.trans_le (Nat.le_add_left _ _))⟩


theorem listed_adj {E : List (V × V)} {x y : V} (ne : x ≠ y) (m : (x,y) ∈ E) :
    (graph E).Adj x y :=
  has m ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩)

theorem test_edges {E : List (V × V)} {p : V → V → Prop}
    (hb : ∀ i j, (i,j) ∈ E → p i j ∧ p j i)
    {x y : V} (e : (graph E).Adj x y) : p x y :=
  let ⟨⟨i,j⟩,m,adj⟩ := occurs e
  ((edge_adj _ _ _ _).mp adj).1.elim
    (fun ⟨a,b⟩ ↦ (congrArg₂ p a b).mpr (hb i j m).1)
    (fun ⟨a,b⟩ ↦ (congrArg₂ p a b).mpr (hb i j m).2)

abbrev EdgeList (n : ℕ) := List (Fin (n+1) × Fin (n+1))

abbrev Verify (E : EdgeList n) (l : Fin (n+1) → ℕ) (h : ℕ)
    {k : ℕ} (color : Fin (n+1) → Fin k) : Prop :=
  l 0 = 0 ∧ (∀ v, l v = 0 → 0 = v) ∧ l (Fin.last n) = h ∧
  (∀ v, l v ≤ h) ∧ (∀ v, l v = h → v = Fin.last n) ∧
  (∀ v, 0 < l v → ∃ u, l u + 1 = l v) ∧
  (∀ u v, l u + 1 = l v → (u,v) ∈ E) ∧
  (∀ i j, (i,j) ∈ E → l j ≤ l i + 1 ∧ l i ≤ l j + 1 ∧ color i ≠ color j)

theorem certify {E : EdgeList n} {k : ℕ} (l : Fin (n+1) → ℕ)
    (color : Fin (n+1) → Fin k) (data : Verify E l h color)
    (hh : 2 ≤ h) (size : n+1 = h+1+w) (kr : k < r) (count : tau (graph E) = t) :
    ∃ P : Net, (∃ f : graph E ≃g P.G, f 0 = P.o ∧ f (Fin.last n) = P.z) ∧ Standard P h w r t :=
  let ⟨z,zero,endh,cap,last,prev,allEdges,check⟩ := data
  have full : Consecutive (graph E) l := fun u v e ↦
    listed_adj (fun ne ↦ Nat.succ_ne_self _ (e.trans (congrArg l ne.symm))) (allEdges u v e)
  have rooted : Layered (graph E) 0 l :=
    ⟨z,zero,fun _ _ e ↦ test_edges (p := fun i j ↦ l j ≤ l i + 1)
       (fun i j m ↦ ⟨(check i j m).1,(check i j m).2.1⟩) e,
     fun v hv ↦
       let ⟨u,hu⟩ := prev v hv
       ⟨u,full u v hu,hu⟩⟩
  have colored : (graph E).Colorable k := ⟨Coloring.mk color fun {_ _} e ↦
    test_edges (p := fun i j ↦ color i ≠ color j)
      (fun i j m ↦ ⟨(check i j m).2.2,(check i j m).2.2.symm⟩) e⟩
  let P : Net := {V := Fin (n+1), G := graph E, o := 0, z := Fin.last n, conn := rooted.connected}
  have ht : P.ht = h := (rooted.dist _).trans endh
  have cost : P.cost = w := Nat.add_left_cancel
    (P.size_eq.symm.trans ((Nat.card_fin (n+1)).trans
      (size.trans (congrArg (fun a ↦ a + 1 + w) ht.symm))))
  ⟨P,⟨Iso.refl,rfl,rfl⟩, ht,cost,
   fun x ↦ (rooted.dist x).trans_le ((cap x).trans_eq ht.symm),
   fun x hx ↦ last x ((rooted.dist x).symm.trans (hx.trans ht)),
   colored.cliqueFree kr,across rooted full cap hh,count⟩


def Based (E : EdgeList n) (P : Net) : Prop :=
  ∃ f : graph E ≃g P.G, f 0 = P.o ∧ f (Fin.last n) = P.z

def Checked (h w r t : ℕ) : GraphList n → Prop
  | [] => True
  | E :: R => (∃ P : Net, Based E P ∧ Standard P h w r t) ∧ Checked h w r t R

variable {W : GraphList n} {E : EdgeList n}

theorem based_same (a : Based E A) (b : Based E B) : A.Same B :=
  let ⟨e,x,y⟩ := a
  let ⟨f,z,u⟩ := b
  ⟨e.symm.trans f,
    (congrArg f ((congrArg e.symm x.symm).trans (e.symm_apply_apply _))).trans z,
    (congrArg f ((congrArg e.symm y.symm).trans (e.symm_apply_apply _))).trans u⟩

theorem checked_at {W : GraphList n} (c : Checked h w r t W) (m : E ∈ W) :
    ∃ P : Net, Based E P ∧ Standard P h w r t :=
  match W with
  | [] => (List.not_mem_nil m).elim
  | _ :: _ => (List.mem_cons.mp m).elim
    (fun e ↦ (congrArg (fun F ↦ ∃ P : Net, Based F P ∧ Standard P h w r t) e).mpr c.1)
    (checked_at c.2)

theorem hit_standard (c : Checked h w r t W) (a : Hit W A) : Standard A h w r t :=
  let ⟨_,m,b⟩ := a
  let ⟨_,witness,s⟩ := checked_at c m
  s.map (based_same witness b)

theorem checked_exists (c : Checked h w r t W) (m : E ∈ W) : ∃ P : Net, Hit W P :=
  let ⟨P,witness,_⟩ := checked_at c m
  ⟨P,E,m,witness⟩

end Classify
end Count25
