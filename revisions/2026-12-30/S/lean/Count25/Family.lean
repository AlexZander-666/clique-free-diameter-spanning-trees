import Count25.Win
import Count25.Existence

/-! # Solution contract for all lengths and unrestricted relabellings -/

open SimpleGraph
namespace Count25
namespace Classify

open Net Layout
variable {V U : Type} [Finite V] [Finite U] {G : SimpleGraph V} {H : SimpleGraph U}
variable {A B : Net} {L : List Net} {h w r t d : ℕ}

theorem iso_diam (e : G ≃g H) (c : G.Connected) : G.diam = H.diam :=
  letI : Nonempty V := c.nonempty
  letI : Nonempty U := (e.connected_iff.mp c).nonempty
  let ⟨a,b,x⟩ := G.exists_dist_eq_diam
  let ⟨i,j,y⟩ := H.exists_dist_eq_diam
  have h := e.connected_iff.mp c
  le_antisymm
    ((x.symm.trans (metric_iso e c a b).symm).trans_le
      (dist_le_diam (connected_iff_ediam_ne_top.mp h)))
    ((y.symm.trans (metric_iso e.symm h i j).symm).trans_le
      (dist_le_diam (connected_iff_ediam_ne_top.mp c)))

theorem iso_admissible (e : G ≃g H) (a : Admissible w d r G) : Admissible w d r H :=
  let ⟨hd,hr,n,c,x,f⟩ := a
  ⟨hd,hr,(Nat.card_congr e.toEquiv).symm.trans n, e.connected_iff.mp c,
    (iso_diam e c).symm.trans x, f.comap e.symm.isContained⟩

/-- Every distribution of the spare edges is valid for one of these run lists. -/
structure Available (L : List Net) (h w r t : ℕ) : Prop where
  base : span L nilVec = h
  cost : mass L = w
  count : weight L = t
  ban : Ban r L
  root : ∀ x, (build L x).Rooted
  good : ∀ x q d, q + (build L x).ht ≤ d → (build L x).Good q d
  permit : ∀ x, Permit L x

theorem no_run (r : ℕ) : Available [] 0 0 r 1 :=
  ⟨rfl,rfl,rfl,trivial,fun _ ↦ point.ext_root pt_rooted _,
    fun _ _ _ h ↦ (point.ext_good pt_rooted _ _ _ h).mpr (pt_good _ _),fun _ ↦ trivial⟩

theorem cap_two {a b q d : ℕ} (e : q + (a+b) ≤ d) :
    a ≤ d ∧ q + a + b ≤ d :=
  ⟨(Nat.le_add_right a b).trans ((Nat.le_add_left _ _).trans e),
    (Nat.add_assoc _ _ _).trans_le e⟩

theorem cap_ext (P : Net) {k q d : ℕ} (e : q + (P.extend k).ht ≤ d) :
    q + k + P.ht ≤ d :=
  (Nat.add_assoc _ _ _).trans_le ((congrArg (q + ·) (P.ext_ht k).symm).trans_le e)

theorem add_run {h' w' t' : ℕ} (a : Standard A h w r t) (b : Available L h' w' r t') :
    Available (A :: L) (h + h') (w + w') r (t * t') :=
  have roots : ∀ x, (A.join (build L (tail x))).Rooted :=
    fun _ ↦ A.join_rooted _ a.rooted (b.root _)
  ⟨(Nat.zero_add _).trans (congrArg₂ Nat.add a.ht b.base),
    congrArg₂ Nat.add a.cost b.cost,congrArg₂ Nat.mul a.count b.count,
    ⟨a.free,b.ban⟩,fun x ↦ Net.ext_root _ (roots x) _,
    fun x q d e ↦
      let Q := build L (tail x)
      have k := cap_ext (A.join Q) (k := x 0) e
      have sub := cap_two ((congrArg (q + x 0 + ·) (A.join_ht Q).symm).trans_le k)
      ((A.join Q).ext_good (roots x) (x 0) q d e).mpr
        (A.join_good_in Q _ _ k (b.root _) (a.good _ (a.ht.symm.trans_le sub.1))
          (b.good _ _ _ sub.2)),fun x ↦ ⟨Or.inl a.closed,b.permit (tail x)⟩⟩

theorem solo_ready (a : Standard A h w r t) : Available [A] h w r t :=
  (congrArg (Available [A] h w r) (Nat.mul_one t)).mp (add_run a (no_run r))

def Budget (L : List Net) (h d : ℕ) (x : Vec) : Prop :=
  h + ∑ i ∈ Finset.range (L.length+1), x i = d

theorem Available.output (a : Available L h w r t) (hd : 3 ≤ d) (hr : 4 ≤ r)
    {x : Vec} (budget : Budget L h d x) :
    Admissible w d r (build L x).G ∧ tau (build L x).G = t :=
  let P := build L x
  have e : P.ht = d := (build_span L x).trans ((span_sum L x).trans
    ((congrArg (· + ∑ i ∈ Finset.range (L.length+1), x i) a.base).trans budget))
  have n := P.size_eq.trans (congrArg₂ Nat.add (congrArg Nat.succ e)
    ((build_mass L x).trans a.cost))
  have dia := P.whole.mpr (a.good x 0 P.ht (Nat.zero_add _).le)
  ⟨⟨hd,hr,n,P.conn,dia.trans e,
     (build_ban ((Nat.le_succ 3).trans hr : 2 < r) L x).mpr a.ban⟩,
    (build_weight L x).trans a.count⟩

theorem Available.exists_length (a : Available L h w r t) (cap : h ≤ d) :
    ∃ x, Budget L h d x :=
  let x := push (d-h) nilVec
  have e : span L x = d := (front_span L _).trans
    ((congrArg (d - h + ·) a.base).trans (Nat.sub_add_cancel cap))
  ⟨x,(congrArg (· + ∑ i ∈ Finset.range (L.length+1), x i) a.base.symm).trans
    ((span_sum L x).symm.trans e)⟩


def Solo (W : Net → Prop) (L : List Net) : Prop := ∃ P, L = [P] ∧ W P
def Double (L : List Net) : Prop := ∃ A B, L = [A,B] ∧ one A ∧ one B
def Empty (L : List Net) : Prop := L = []

def ListLimit (L : List Net) (t : ℕ) (F : List Net → Prop) : Prop :=
  weight L ≤ t ∧ (weight L = t → F L)

def Upper (w d r t : ℕ) (F : List Net → Prop) : Prop :=
  ∀ L x, Template w r L → Fits L x d → ListLimit L t F

/-- Maximum, attainability, unrestricted two-way classification, and every length vector. -/
structure Solution (w d r h t : ℕ) (F : List Net → Prop) : Prop where
  value : optimum w d r = t
  attained : ∃ P : Net, Admissible w d r P.G ∧ tau P.G = t
  bound : ∀ {V : Type} [Finite V] {G : SimpleGraph V}, Admissible w d r G → tau G ≤ t
  all_lengths : ∀ L, F L → (∃ x, Budget L h d x) ∧
    ∀ x, Budget L h d x → Admissible w d r (build L x).G ∧ tau (build L x).G = t
  exact : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    (Admissible w d r G ∧ tau G = t) ↔
    ∃ L x, F L ∧ Budget L h d x ∧ Nonempty ((build L x).G ≃g G)

theorem finish {F : List Net → Prop}
    (hd : 3 ≤ d) (hr : 4 ≤ r) (cap : h ≤ d)
    (ub : Upper w d r t F) (ne : ∃ L, F L)
    (valid : ∀ L, F L → Available L h w r t) :
    Solution w d r h t F :=
  have bound : ∀ {V : Type} [Finite V] {G : SimpleGraph V}, Admissible w d r G → tau G ≤ t :=
    fun {_} [_] {_} a ↦
      let ⟨L,x,c,fit,_,e⟩ := complete a
      e.trans_le (ub L x c fit).1
  have witness : ∃ P : Net, Admissible w d r P.G ∧ tau P.G = t :=
    let ⟨L,a⟩ := ne
    let ⟨x,hx⟩ := (valid L a).exists_length cap
    ⟨build L x,(valid L a).output hd hr hx⟩
  have opt : optimum w d r = t :=
    let ⟨_,a,e⟩ := Layout.attained w hd hr
    let ⟨_,a',e'⟩ := witness
    le_antisymm (e.symm.trans_le (bound a)) (e'.symm.trans_le (upper a'))
  ⟨opt,witness,bound,
    fun L a ↦ ⟨(valid L a).exists_length cap,fun _ hx ↦ (valid L a).output hd hr hx⟩,
    fun {_} [_] _G ↦
      ⟨fun ⟨a,e⟩ ↦
        let ⟨L,x,c,fit,f,tg⟩ := complete a
        have fl := (ub L x c fit).2 (tg.symm.trans e)
        have size : Budget L h d x :=
          (congrArg (· + ∑ i ∈ Finset.range (L.length+1), x i) (valid L fl).base.symm).trans
            ((span_sum L x).symm.trans fit.1)
        ⟨L,x,fl,size,f⟩,
       fun ⟨L,_,fl,size,⟨f⟩⟩ ↦
        have arg := (valid L fl).output hd hr size
        ⟨iso_admissible f arg.1,(tau_iso f).symm.trans arg.2⟩⟩⟩

theorem finish_solo {W : Net → Prop} (hd : 3 ≤ d) (hr : 4 ≤ r) (cap : h ≤ d)
    (ub : Upper w d r t (Solo W)) (ne : ∃ P, W P)
    (valid : ∀ {P : Net}, W P → Standard P h w r t) :
    Solution w d r h t (Solo W) :=
  let ⟨P,p⟩ := ne
  finish hd hr cap ub ⟨[P],P,rfl,p⟩ fun _ ⟨_A,e,m⟩ ↦
    (congrArg (fun L ↦ Available L h w r t) e).mpr (solo_ready (valid m))

end Classify
end Count25
