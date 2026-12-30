import Count25.Paths

/-! # Exact unbounded lengths with finitely many positive-excess runs -/

open SimpleGraph
namespace Count25
namespace Layout

open Net
abbrev Vec := ℕ → ℕ
def tail (x : Vec) : Vec := fun i ↦ x (i+1)
def push (n : ℕ) (x : Vec) : Vec
  | 0 => n
  | i+1 => x i
def nilVec : Vec := fun _ ↦ 0

/-- A list entry is a whole maximal run of wide layers, with its incident singleton(s).
The coordinate before it counts bridge edges, zero indicating a shared point. -/
noncomputable def build : List Net → Vec → Net
  | [], x => point.extend (x 0)
  | A :: L, x => (A.join (build L (tail x))).extend (x 0)

noncomputable def mass : List Net → ℕ
  | [] => 0
  | A :: L => A.cost + mass L

noncomputable def span : List Net → Vec → ℕ
  | [], x => x 0
  | A :: L, x => x 0 + (A.ht + span L (tail x))

noncomputable def weight : List Net → ℕ
  | [] => 1
  | A :: L => tau A.G * weight L

def Clean : List Net → Prop
  | [] => True
  | A :: L => A.Atom ∧ 0 < A.cost ∧ Clean L

def Ban (r : ℕ) : List Net → Prop
  | [] => True
  | A :: L => A.G.CliqueFree r ∧ Ban r L

/-- A wide terminal level cannot be followed by a bridge or another run. -/
def Permit : List Net → Vec → Prop
  | [], _ => True
  | A :: L, x => (A.Closed ∨ span L (tail x) = 0) ∧ Permit L (tail x)

def Rows : List Net → Vec → ℕ → ℕ → Prop
  | [], _, _, _ => True
  | A :: L, x, q, d => A.Good (q + x 0) d ∧ Rows L (tail x) (q + x 0 + A.ht) d

def Fits (L : List Net) (x : Vec) (d : ℕ) : Prop :=
  span L x = d ∧ Permit L x ∧ Rows L x 0 d

theorem build_mass (L : List Net) (x : Vec) : (build L x).cost = mass L :=
  match L with
  | [] => (point.ext_cost _).trans pt_cost
  | A :: T => (Net.ext_cost _ _).trans
    ((A.join_cost _).trans (congrArg (A.cost + ·) (build_mass T (tail x))))

theorem build_span (L : List Net) (x : Vec) : (build L x).ht = span L x :=
  match L with
  | [] => (point.ext_ht _).trans ((congrArg (x 0 + ·) pt_ht).trans (Nat.add_zero _))
  | A :: T => (Net.ext_ht _ _).trans
    (congrArg (x 0 + ·) ((A.join_ht _).trans
      (congrArg (A.ht + ·) (build_span T (tail x)))))

theorem build_weight (L : List Net) (x : Vec) : tau (build L x).G = weight L :=
  match L with
  | [] => (point.ext_trees _).trans pt_trees
  | A :: T => (Net.ext_trees _ _).trans
    ((A.join_trees _).trans (congrArg (tau A.G * ·) (build_weight T (tail x))))

theorem build_ban {r : ℕ} (hr : 2 < r) (L : List Net) (x : Vec) :
    (build L x).G.CliqueFree r ↔ Ban r L :=
  match L with
  | [] => (point.ext_free hr _).trans (iff_true_intro (pt_free hr.le))
  | A :: T => (Net.ext_free _ hr _).trans
    ((A.join_free _ (Nat.lt_trans (Nat.lt_succ_self 1) hr)).trans
      (and_congr_right fun _ ↦ build_ban hr T (tail x)))

theorem build_root (L : List Net) (x : Vec) (clean : Clean L) : (build L x).Rooted :=
  match L with
  | [] => point.ext_root pt_rooted _
  | A :: T => Net.ext_root _ (A.join_rooted _ clean.1.1 (build_root T (tail x) clean.2.2)) _

theorem length_le (L : List Net) (h : Clean L) : L.length ≤ mass L :=
  match L with
  | [] => le_rfl
  | _ :: T => (Nat.add_comm _ _).trans_le
    (Nat.add_le_add h.2.1 (length_le T h.2.2))


theorem build_rows (L : List Net) (x : Vec) (q d : ℕ) (clean : Clean L)
    (h : q + (build L x).ht ≤ d) :
    (build L x).Good q d ↔ Rows L x q d :=
  match L with
  | [] => (point.ext_good pt_rooted (x 0) q d h).trans (iff_true_intro (pt_good _ _))
  | A :: T =>
    let B := build T (tail x)
    have hb := build_root T (tail x) clean.2.2
    have ha := A.join_rooted B clean.1.1 hb
    have e : q + (build (A :: T) x).ht = q + x 0 + (A.join B).ht :=
      (congrArg (q + ·) ((A.join B).ext_ht (x 0))).trans (Nat.add_assoc _ _ _).symm
    have sub := e.symm.trans_le h
    have e' : q + x 0 + A.ht + B.ht = q + x 0 + (A.join B).ht :=
      (Nat.add_assoc _ _ _).trans (congrArg (q + x 0 + ·) (A.join_ht B).symm)
    ((A.join B).ext_good ha (x 0) q d h).trans
      ((A.join_good B sub hb).trans (and_congr_right
        fun _ ↦ build_rows T (tail x) (q + x 0 + A.ht) d clean.2.2 (e'.trans_le sub)))

theorem rows_iff_diam (L : List Net) (x : Vec) (d : ℕ) (clean : Clean L) (total : span L x = d) :
    Rows L x 0 d ↔ (build L x).G.diam = d :=
  let P := build L x
  have e : P.ht = d := (build_span L x).trans total
  (build_rows L x 0 d clean ((Nat.zero_add _).trans e).le).symm.trans
    ((iff_of_eq (congrArg (P.Good 0) e.symm)).trans
      (P.whole.symm.trans (iff_of_eq (congrArg (P.G.diam = ·) e))))

theorem sound {L : List Net} {x : Vec} {d w r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r)
    (clean : Clean L) (m : mass L = w) (ban : Ban r L) (fit : Fits L x d) :
    Admissible w d r (build L x).G ∧ tau (build L x).G = weight L :=
  let P := build L x
  have e := (build_span L x).trans fit.1
  have n : Nat.card P.V = d + 1 + w := P.size_eq.trans
    (congrArg₂ Nat.add (congrArg Nat.succ e) ((build_mass L x).trans m))
  have ht : 2 < r := Nat.le_trans (Nat.le_succ 3) hr
  ⟨⟨hd,hr,n,P.conn,(rows_iff_diam L x d clean fit.1).mp fit.2.2,
     (build_ban ht L x).mpr ban⟩,build_weight L x⟩


def Labelled (L : List Net) : Prop := ∀ A ∈ L, A.V = Fin (Nat.card A.V)

theorem bump (L : List Net) (x : Vec) :
    build L (push (x 0 + 1) (tail x)) = link.join (build L x) :=
  match L with
  | [] => rfl
  | _ :: _ => rfl

theorem bump_permit (L : List Net) (x : Vec) (h : Permit L x) :
    Permit L (push (x 0 + 1) (tail x)) :=
  match L with
  | [] => trivial
  | _ :: _ => h

theorem single_map {P Q : Net} (h : P.Same Q) {i : ℕ} (hs : P.Single i) : Q.Single i :=
  let ⟨e,l,_⟩ := h.level
  let ⟨x,hx,only⟩ := hs
  ⟨e x,(l x).trans hx,fun y hy ↦
    let ⟨v,hv⟩ := e.surjective y
    have ev := only v ((l v).symm.trans ((congrArg (Q.G.dist Q.o) hv).trans hy))
    hv.symm.trans (congrArg e ev)⟩

theorem atom_map {P Q : Net} (h : P.Same Q) (ha : P.Atom) : Q.Atom :=
  ⟨h.rooted ha.1, ha.2.1.trans_eq h.ht,fun i pos lt s ↦
    ha.2.2 i pos (lt.trans_eq h.ht.symm) (single_map h.symm s)⟩

theorem label (A : Net) : ∃ B : Net, B.V = Fin (Nat.card B.V) ∧ B.Same A :=
  letI := Fintype.ofFinite A.V
  let f := (Fintype.equivFinOfCardEq (α := A.V) Nat.card_eq_fintype_card.symm).symm
  let e := Iso.comap f A.G
  let B : Net := {
    V := Fin (Nat.card A.V)
    G := A.G.comap f
    o := f.symm A.o
    z := f.symm A.z
    conn := e.connected_iff.mpr A.conn }
  have same : B.Same A := ⟨e,f.apply_symm_apply _,f.apply_symm_apply _⟩
  ⟨B,congrArg Fin same.card.symm,same⟩

def Encodes (P : Net) : Prop :=
  ∃ L x, Clean L ∧ Labelled L ∧ Permit L x ∧ (build L x).Same P

theorem cons_label {B : Net} {L : List Net} (b : B.V = Fin (Nat.card B.V))
    (l : Labelled L) : Labelled (B :: L) :=
  fun X hx ↦ (List.mem_cons.mp hx).elim
    (fun ex ↦ (congrArg (fun A : Net ↦ A.V = Fin (Nat.card A.V)) ex).mpr b) (l X)

theorem encode_last (A : Net) (ha : A.Atom) : Encodes A :=
  if c : A.cost = 0 then
    ⟨[],push 1 nilVec,trivial,fun _ h ↦ (List.not_mem_nil h).elim,trivial,
      link.join_pt.trans (atom_zero A ha c)⟩
  else
    let ⟨B,b,h⟩ := label A
    have high := Nat.pos_of_ne_zero (mt (Eq.trans h.cost.symm) c)
    ⟨[B],nilVec,⟨atom_map h.symm ha,high,trivial⟩,
      cons_label b (fun _ m ↦ (List.not_mem_nil m).elim),⟨Or.inr rfl,trivial⟩,
      B.join_pt.trans h⟩

theorem encode_step (P A B : Net) (ha : A.Atom) (cl : A.Closed)
    (_ : B.Rooted) (_ : 0 < B.ht) (_ : A.ht + B.ht = P.ht) (same : (A.join B).Same P)
    (prev : Encodes B) : Encodes P :=
  let ⟨L,x,clean,lab,p,s⟩ := prev
  if c : A.cost = 0 then
    have hs := (link.join_same _ _ _ (atom_zero A ha c) s).trans same
    ⟨L,push (x 0 + 1) (tail x),clean,lab,bump_permit L x p,
      (congrArg (fun Y : Net ↦ Y.Same P) (bump L x)).mpr hs⟩
  else
    let ⟨T,b,h⟩ := label A
    have high := Nat.pos_of_ne_zero (mt (Eq.trans h.cost.symm) c)
    ⟨T :: L, push 0 x, ⟨atom_map h.symm ha,high,clean⟩, cons_label b lab,
      ⟨Or.inl (h.symm.closed cl),p⟩, (T.join_same _ _ _ h s).trans same⟩

theorem encode (P : Net) (hp : P.Rooted) (pos : 0 < P.ht) : Encodes P :=
  P.atoms_induction Encodes encode_last encode_step hp pos


def Template (w r : ℕ) (L : List Net) : Prop :=
  Clean L ∧ Labelled L ∧ mass L = w ∧ Ban r L

/-- Reconstruct the original graph itself up to an unrestricted bijection on vertices.
All hypotheses are checked on that one graph. -/
theorem complete {V : Type} [Finite V] {G : SimpleGraph V} {w d r : ℕ}
    (a : Admissible w d r G) :
    ∃ L x, Template w r L ∧ Fits L x d ∧ Nonempty ((build L x).G ≃g G) ∧ tau G = weight L :=
  let ⟨hd,hr,n,hc,diam,hf⟩ := a
  letI : Nonempty V := hc.nonempty
  let ⟨o,z,hz⟩ := G.exists_dist_eq_diam
  let P : Net := {V := V, G := G, o := o, z := z, conn := hc}
  have hi : P.ht = d := hz.trans diam
  have aa : P.Good 0 P.ht := P.whole.mp hz.symm
  have hp : P.Rooted := fun x ↦ aa.1 o x
  have pos : 0 < P.ht := ((Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)).trans hd |>.trans_eq hi.symm)
  let ⟨L,x,c,l,p,s⟩ := encode P hp pos
  have total := (build_span L x).symm.trans (s.ht.trans hi)
  have size : P.cost = w := Nat.add_left_cancel
    (P.size_eq.symm.trans (n.trans (congrArg (fun k ↦ k + 1 + w) hi.symm)))
  have cost := (build_mass L x).symm.trans (s.cost.trans size)
  have ht : 2 < r := Nat.le_trans (Nat.le_succ 3) hr
  have ban := (build_ban ht L x).mp (s.symm.free hf)
  have gg := s.symm.good ((congrArg (P.Good 0) hi).mp aa)
  have rows := (build_rows L x 0 d c
    ((Nat.zero_add _).trans (s.ht.trans hi)).le).mp gg
  ⟨L,x,⟨c,l,cost,ban⟩,⟨total,p,rows⟩,s.elim (fun e _ ↦ ⟨e⟩),s.trees.symm.trans (build_weight L x)⟩

end Layout
end Count25
