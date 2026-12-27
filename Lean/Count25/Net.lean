import Count25.Join
import Count25.Width

/-! # Pointed finite graphs, with exact equivalence and distance tests -/

open SimpleGraph
namespace Count25

structure Net where
  V : Type
  [fin : Finite V]
  G : SimpleGraph V
  o : V
  z : V
  conn : G.Connected

attribute [instance] Net.fin

namespace Net
noncomputable section

variable (P Q : Net)

def ht := P.G.dist P.o P.z
def cost := Nat.card P.V - (P.ht + 1)
def Rooted := ∀ x, P.G.dist P.o x ≤ P.ht
def Closed := ∀ x, P.G.dist P.o x = P.ht → x = P.z
def Small (d : ℕ) := ∀ x y, P.G.dist x y ≤ d
def Back (q : ℕ) := ∀ x, P.G.dist x P.z ≤ q + P.ht
def Good (q d : ℕ) := P.Small d ∧ P.Back q

/-- An isomorphism of *every* edge which carries both marked vertices. -/
def Same := ∃ e : P.G ≃g Q.G, e P.o = Q.o ∧ e P.z = Q.z

theorem refl : P.Same P := ⟨Iso.refl,rfl,rfl⟩

variable {P Q} {R : Net}

theorem Same.symm (h : P.Same Q) : Q.Same P :=
  let ⟨e,a,b⟩ := h
  ⟨e.symm,(congrArg e.symm a.symm).trans (e.symm_apply_apply _),
    (congrArg e.symm b.symm).trans (e.symm_apply_apply _)⟩

theorem Same.trans (h : P.Same Q) (k : Q.Same R) : P.Same R :=
  let ⟨e,a,b⟩ := h
  let ⟨f,c,d⟩ := k
  ⟨e.trans f,(congrArg f a).trans c,(congrArg f b).trans d⟩

theorem Same.ht (h : P.Same Q) : P.ht = Q.ht :=
  let ⟨e,a,b⟩ := h
  (metric_iso e P.conn _ _).symm.trans (congrArg₂ Q.G.dist a b)

theorem Same.card (h : P.Same Q) : Nat.card P.V = Nat.card Q.V :=
  let ⟨e,_,_⟩ := h
  Nat.card_congr e.toEquiv

theorem Same.trees (h : P.Same Q) : tau P.G = tau Q.G :=
  let ⟨e,_,_⟩ := h
  tau_iso e

theorem Same.cost (h : P.Same Q) : P.cost = Q.cost :=
  congrArg₂ Nat.sub h.card (congrArg Nat.succ h.ht)

theorem Same.free (h : P.Same Q) {r : ℕ} (hf : P.G.CliqueFree r) : Q.G.CliqueFree r :=
  let ⟨e,_,_⟩ := h
  hf.comap e.symm.isContained

theorem Same.good (h : P.Same Q) {q d : ℕ} (hg : P.Good q d) : Q.Good q d :=
  let ⟨e,_,b⟩ := h
  have tr : ∀ x y, Q.G.dist x y = P.G.dist (e.symm x) (e.symm y) :=
    fun x y ↦ (metric_iso e.symm Q.conn x y).symm
  have ret := (congrArg e.symm b.symm).trans (e.symm_apply_apply P.z)
  ⟨fun x y ↦ (tr x y).trans_le (hg.1 _ _),
    fun x ↦ ((tr x Q.z).trans (congrArg (P.G.dist _) ret)).trans_le
      ((hg.2 _).trans_eq (congrArg (q + ·) h.ht))⟩

theorem Same.level (h : P.Same Q) :
    ∃ e : P.G ≃g Q.G, (∀ v, Q.G.dist Q.o (e v) = P.G.dist P.o v) ∧ e P.z = Q.z :=
  let ⟨e,a,b⟩ := h
  ⟨e,fun v ↦ (congrArg (fun t ↦ Q.G.dist t (e v)) a.symm).trans
    (metric_iso e P.conn _ _),b⟩

theorem Same.rooted (h : P.Same Q) (hr : P.Rooted) : Q.Rooted :=
  let ⟨e,a,_⟩ := h.level
  fun x ↦
    let ⟨_,hv⟩ := e.surjective x
    ((congrArg (Q.G.dist Q.o) hv.symm).trans (a _)).trans_le ((hr _).trans_eq h.ht)

theorem Same.closed (h : P.Same Q) (hc : P.Closed) : Q.Closed :=
  let ⟨e,a,b⟩ := h.level
  fun x hx ↦
    let ⟨v,hv⟩ := e.surjective x
    have eq := (a v).symm.trans ((congrArg (Q.G.dist Q.o) hv).trans (hx.trans h.ht.symm))
    hv.symm.trans ((congrArg e (hc v eq)).trans b)


variable (P Q)

theorem size_lb : P.ht + 1 ≤ Nat.card P.V :=
  have existsAt : ∀ i : Fin (P.ht + 1), ∃ v, P.G.dist P.o v = i.val :=
    fun i ↦ level_exists P.conn (rfl : P.G.dist P.o P.z = P.ht) i.val
      (Nat.le_of_lt_succ i.isLt)
  let f := fun i ↦ Classical.choose (existsAt i)
  have inj : Function.Injective f := fun i j e ↦
    Fin.ext (((Classical.choose_spec (existsAt i)).symm.trans (congrArg (P.G.dist P.o) e)).trans
      (Classical.choose_spec (existsAt j)))
  (Nat.card_fin (P.ht + 1)).symm.trans_le (Nat.card_le_card_of_injective f inj)

theorem size_eq : Nat.card P.V = P.ht + 1 + P.cost :=
  (Nat.add_sub_of_le P.size_lb).symm

/-- Exact diameter on a rooted graph as both a global cap and the terminal distance test. -/
theorem whole : P.G.diam = P.ht ↔ P.Good 0 P.ht :=
  have eq := (bfs_layered P.conn P.o).diam_iff (rfl : P.G.dist P.o P.z = P.ht)
  ⟨fun hd ↦ ⟨eq.mp hd,fun x ↦ (eq.mp hd x P.z).trans_eq (Nat.zero_add _).symm⟩,
     fun h ↦ eq.mpr h.1⟩

def glue := Glue.basic P.z Q.o

def join : Net where
  V := Glue.Space P.V Q.o
  fin :=
    letI := Fintype.ofFinite P.V
    letI := Fintype.ofFinite {y : Q.V // y ≠ Q.o}
    Finite.of_fintype _
  G := (P.glue Q).join P.G Q.G
  o := (P.glue Q).i P.o
  z := (P.glue Q).j Q.z
  conn := (P.glue Q).connected_join _ _ P.conn Q.conn

theorem join_ht : (P.join Q).ht = P.ht + Q.ht :=
  (P.glue Q).dist_cross P.conn Q.conn P.o Q.z

theorem join_cost : (P.join Q).cost = P.cost + Q.cost :=
  have sz : Nat.card (P.join Q).V + 1 = Nat.card P.V + Nat.card Q.V :=
    (P.glue Q).plus_one
  have e := P.join_ht Q
  have x := P.size_eq
  have y := Q.size_eq
  have z := (P.join Q).size_eq
  by omega

theorem join_trees : tau (P.join Q).G = tau P.G * tau Q.G :=
  (P.glue Q).tau_join P.G Q.G

theorem join_free {r : ℕ} (hr : 1 < r) :
    (P.join Q).G.CliqueFree r ↔ P.G.CliqueFree r ∧ Q.G.CliqueFree r :=
  (P.glue Q).clique_join hr

theorem join_same (R S : Net) (he : P.Same R) (hf : Q.Same S) :
    (P.join Q).Same (R.join S) :=
  let ⟨e,a,b⟩ := he
  let ⟨f,c,d⟩ := hf
  let ⟨k,hi,hj⟩ := (R.glue S).realize e f P.z Q.o b c
  ⟨k,(hi P.o).trans (congrArg (R.glue S).i a),(hj Q.z).trans (congrArg (R.glue S).j d)⟩


theorem join_rooted (hp : P.Rooted) (hq : Q.Rooted) : (P.join Q).Rooted :=
  let g := P.glue Q
  let K := P.join Q
  fun x ↦ (g.cover x).elim
    (fun ⟨a,ha⟩ ↦ ((congrArg (K.G.dist K.o) ha.symm).trans
      (g.dist_left P.conn Q.conn _ a)).trans_le
        (((hp a).trans (Nat.le_add_right _ Q.ht)).trans_eq (P.join_ht Q).symm))
    (fun ⟨b,hb⟩ ↦ ((congrArg (K.G.dist K.o) hb.symm).trans
      (g.dist_cross P.conn Q.conn _ b)).trans_le
        ((Nat.add_le_add_left (hq b) P.ht).trans_eq (P.join_ht Q).symm))

theorem join_closed (hp : P.Rooted) (hq : Q.Closed) (pos : 0 < Q.ht) :
    (P.join Q).Closed :=
  let g := P.glue Q
  let K := P.join Q
  fun x hx ↦ (g.cover x).elim
    (fun ⟨a,ha⟩ ↦
      have e : P.ht + Q.ht = P.G.dist P.o a :=
        ((P.join_ht Q).symm.trans hx.symm).trans
          ((congrArg (K.G.dist K.o) ha.symm).trans (g.dist_left P.conn Q.conn _ a))
      (Nat.not_lt_of_ge (e.trans_le (hp a)) (Nat.lt_add_of_pos_right pos)).elim)
    (fun ⟨b,hb⟩ ↦
      have e : P.ht + Q.G.dist Q.o b = P.ht + Q.ht :=
        (g.dist_cross P.conn Q.conn P.o b).symm.trans
          ((congrArg (K.G.dist K.o) hb).trans (hx.trans (P.join_ht Q)))
      hb.symm.trans (congrArg g.j (hq b (Nat.add_left_cancel e))))

theorem join_good_out (q d : ℕ) (ok : (P.join Q).Good q d) :
    P.Good q d ∧ Q.Good (q + P.ht) d :=
  let g := P.glue Q
  have e : q + (P.join Q).ht = q + P.ht + Q.ht :=
    (congrArg (q + ·) (P.join_ht Q)).trans (Nat.add_assoc _ _ _).symm
  ⟨⟨fun x y ↦ (g.dist_left P.conn Q.conn x y).symm.trans_le (ok.1 _ _),
     fun x ↦ Nat.le_of_add_le_add_right
       ((g.dist_cross P.conn Q.conn x Q.z).symm.trans_le ((ok.2 (g.i x)).trans_eq e))⟩,
   ⟨fun x y ↦ (g.dist_right P.conn Q.conn x y).symm.trans_le (ok.1 _ _),
     fun y ↦ (g.dist_right P.conn Q.conn y Q.z).symm.trans_le
       ((ok.2 (g.j y)).trans_eq e)⟩⟩

theorem join_good_in (q d : ℕ) (h : q + (P.join Q).ht ≤ d) (hq : Q.Rooted)
    (a : P.Good q d) (b : Q.Good (q + P.ht) d) : (P.join Q).Good q d :=
  let g := P.glue Q
  let K := P.join Q
  have e : q + (P.join Q).ht = q + P.ht + Q.ht :=
    (congrArg (q + ·) (P.join_ht Q)).trans (Nat.add_assoc _ _ _).symm
  have cross : ∀ x y, K.G.dist (g.i x) (g.j y) ≤ d :=
    fun x y ↦ (g.dist_cross P.conn Q.conn x y).trans_le
      ((Nat.add_le_add (a.2 x) (hq y)).trans (e.symm.trans_le h))
  have pairs : ∀ x y, K.G.dist x y ≤ d :=
    fun x y ↦ (g.cover x).elim
      (fun ⟨u,hu⟩ ↦ (g.cover y).elim
        (fun ⟨v,hv⟩ ↦ (congrArg₂ K.G.dist hu hv).symm.trans_le
          ((g.dist_left P.conn Q.conn u v).trans_le (a.1 u v)))
        (fun ⟨v,hv⟩ ↦ (congrArg₂ K.G.dist hu hv).symm.trans_le (cross u v)))
      (fun ⟨u,hu⟩ ↦ (g.cover y).elim
        (fun ⟨v,hv⟩ ↦ (congrArg₂ K.G.dist hu hv).symm.trans_le (dist_comm.trans_le (cross v u)))
        (fun ⟨v,hv⟩ ↦ (congrArg₂ K.G.dist hu hv).symm.trans_le
          ((g.dist_right P.conn Q.conn u v).trans_le (b.1 u v))))
  ⟨pairs,fun x ↦ (g.cover x).elim
    (fun ⟨u,hu⟩ ↦ ((congrArg (fun t ↦ K.G.dist t K.z) hu.symm).trans
      (g.dist_cross P.conn Q.conn u Q.z)).trans_le
        ((Nat.add_le_add_right (a.2 u) Q.ht).trans_eq e.symm))
    (fun ⟨v,hv⟩ ↦ ((congrArg (fun t ↦ K.G.dist t K.z) hv.symm).trans
      (g.dist_right P.conn Q.conn v Q.z)).trans_le ((b.2 v).trans_eq e.symm))⟩

theorem join_good {q d : ℕ} (h : q + (P.join Q).ht ≤ d) (hq : Q.Rooted) :
    (P.join Q).Good q d ↔ P.Good q d ∧ Q.Good (q + P.ht) d :=
  ⟨P.join_good_out Q q d,fun ⟨a,b⟩ ↦ P.join_good_in Q q d h hq a b⟩

end
end Net
end Count25
