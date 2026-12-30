import Count25.Support
import Count25.Tables
import Count25.Unrooted

/-! # A bounded finite family of actual solutions, including every tie -/

open SimpleGraph
namespace Count25
namespace Rule

open Layout Net

abbrev Mask (w : ℕ) := Fin (w+1) → Bool
abbrev Lengths (w : ℕ) := Fin (w+1) → ℕ
abbrev Code (w : ℕ) := List Net × Mask w

variable {w d r : ℕ} {L : List Net}

def flags (p : Mask w) : Flags := fun i ↦ if h : i < w+1 then p ⟨i,h⟩ else false
def vec (u : Lengths w) : Vec := fun i ↦ if h : i < w+1 then u ⟨i,h⟩ else 0
def restrict (w : ℕ) (x : Vec) : Lengths w := fun i ↦ x i.val
def signature (w : ℕ) (x : Vec) : Mask w := fun i ↦ decide (0 < x i.val)

def Member (Z : Code w) (d : ℕ) (u : Lengths w) : Prop :=
  Signs Z.1 (flags Z.2) (vec u) ∧ Fits Z.1 (vec u) d

noncomputable def trial (Z : Code w) (d : ℕ) : Lengths w :=
  restrict w (fill Z.1 (flags Z.2) d)

noncomputable def expand (Z : Code w) (u : Lengths w) : Net := build Z.1 (vec u)

theorem sign_of (L : List Net) (p : Flags) (x : Vec)
    (h : ∀ i, i ≤ L.length → (p i = true ↔ 0 < x i)) : Signs L p x :=
  match L with
  | [] => h 0 le_rfl
  | _ :: T => ⟨h 0 (Nat.zero_le _),sign_of T (next p) (tail x)
      (fun i a ↦ h (i+1) (Nat.succ_le_succ a))⟩

theorem sign_get (L : List Net) (p : Flags) (x : Vec) (h : Signs L p x)
    (i : ℕ) (hi : i ≤ L.length) : p i = true ↔ 0 < x i :=
  match L,i with
  | [],0 => h
  | [],_+1 => (Nat.not_succ_le_zero _ hi).elim
  | _ :: _,0 => h.1
  | _ :: T,j+1 => sign_get T (next p) (tail x) h.2 j (Nat.le_of_succ_le_succ hi)

theorem cut_agree (x : Vec) (k : L.length ≤ w) :
    ∀ i, i ≤ L.length → x i = vec (restrict w x) i :=
  fun i h ↦ (show vec (restrict w x) i = x i from dif_pos (Nat.lt_succ_of_le (h.trans k))).symm

theorem truncate {Z : Code w} (k : Z.1.length ≤ w) {x : Vec}
    (hs : Signs Z.1 (flags Z.2) x) (a : Fits Z.1 x d) :
    Member Z d (restrict w x) :=
  have e := cut_agree x k
  ⟨sign_of _ _ _ fun i h ↦ (sign_get _ _ _ hs i h).trans
     (iff_of_eq (congrArg (0 < ·) (e i h))),
    (fit_coords _ _ _ _ e).mp a⟩

theorem sig (x : Vec) (k : L.length ≤ w) : Signs L (flags (signature w x)) x :=
  sign_of _ _ _ fun i h ↦
    (iff_of_eq (congrArg (· = true)
      (show flags (signature w x) i = decide (0 < x i) from
        dif_pos (Nat.lt_succ_of_le (h.trans k))))).trans decide_eq_true_iff

theorem len (c : Template w r L) : L.length ≤ w := (length_le _ c.1).trans_eq c.2.2.1

theorem nonempty_iff {Z : Code w} (c : Template w r Z.1) :
    (∃ u, Member Z d u) ↔ Member Z d (trial Z d) :=
  ⟨fun ⟨u,s,a⟩ ↦
    have m := (fixed_iff Z.1 (flags Z.2) d).mp ⟨vec u,s,a⟩
    truncate (len c) m.1 m.2,fun h ↦ ⟨_,h⟩⟩


/-- No d- or r-dependent enumeration size, even before testing the fixed signs. -/
def codeSpace (w : ℕ) : Set (Code w) := (codes w w) ×ˢ Set.univ

theorem codeSpace_finite (w : ℕ) : (codeSpace w).Finite :=
  (codes_finite w w).prod Set.finite_univ

def Eligible (w d r : ℕ) (Z : Code w) : Prop :=
  Template w r Z.1 ∧ Member Z d (trial Z d)

theorem eligible_finite (w d r : ℕ) : {Z | Eligible w d r Z}.Finite :=
  (codeSpace_finite w).subset fun _ h ↦ ⟨template_in h.1,Set.mem_univ _⟩

noncomputable def pool (w d r : ℕ) := (eligible_finite w d r).toFinset

theorem pool_iff {Z : Code w} : Z ∈ pool w d r ↔ Template w r Z.1 ∧ ∃ u, Member Z d u :=
  (eligible_finite _ _ _).mem_toFinset.trans
    ⟨fun h ↦ ⟨h.1,⟨_,h.2⟩⟩, fun h ↦ ⟨h.1,(nonempty_iff h.1).mp h.2⟩⟩

noncomputable def best (w d r : ℕ) : ℕ := (pool w d r).sup (fun Z ↦ weight Z.1)
noncomputable def answers (w d r : ℕ) := (pool w d r).filter fun Z ↦ weight Z.1 = best w d r

theorem add_code {x : Vec} (c : Template w r L) (f : Fits L x d) :
    (L,signature w x) ∈ pool w d r :=
  pool_iff.mpr ⟨c,restrict w x,truncate (Z := (L,signature w x)) (len c) (sig x (len c)) f⟩

theorem best_eq (w d r : ℕ) : best w d r = optimum w d r :=
  le_antisymm
    (Finset.sup_le fun _ m ↦
      let ⟨c,_,_,fit⟩ := pool_iff.mp m
      Finset.le_sup (f := weight) (in_feasible c fit))
    (Finset.sup_le fun _ m ↦
      let ⟨c,fit⟩ := feasible_iff.mp m
      Finset.le_sup (f := fun Z : Code w ↦ weight Z.1) (add_code c fit))

theorem witness {Z : Code w} (m : Z ∈ answers w d r) : Member Z d (trial Z d) :=
  ((eligible_finite _ _ _).mem_toFinset.mp (Finset.mem_filter.mp m).1).2

theorem output {Z : Code w} {u : Lengths w} (hd : 3 ≤ d) (hr : 4 ≤ r)
    (m : Z ∈ answers w d r) (h : Member Z d u) :
    Admissible w d r (expand Z u).G ∧ tau (expand Z u).G = best w d r :=
  have mh := Finset.mem_filter.mp m
  have c := (pool_iff.mp mh.1).1
  have s := sound hd hr c.1 c.2.2.1 c.2.2.2 h.2
  ⟨s.1,s.2.trans mh.2⟩


variable {V : Type} [Finite V] {G : SimpleGraph V}

theorem optimal (a : Admissible w d r G) : tau G ≤ best w d r :=
  (upper a).trans_eq (best_eq w d r).symm

theorem every_graph (a : Admissible w d r G) :
    ∃ Z ∈ pool w d r, ∃ u, Member Z d u ∧ Nonempty ((expand Z u).G ≃g G) ∧ tau G = weight Z.1 :=
  let ⟨L,x,c,h,f,tg⟩ := complete a
  let Z : Code w := (L,signature w x)
  let u := restrict w x
  have ee : build L x = expand Z u := (relevant _ _ _ (cut_agree x (len c))).1
  ⟨Z,add_code c h,u,truncate (len c) (sig x (len c)) h,
    (congrArg (fun A : Net ↦ Nonempty (A.G ≃g G)) ee).mp f,tg⟩

theorem exact (hd : 3 ≤ d) (hr : 4 ≤ r) (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = best w d r ↔
      ∃ Z ∈ answers w d r, ∃ u, Member Z d u ∧ Nonempty ((expand Z u).G ≃g G) :=
  ⟨fun ⟨a,e⟩ ↦
     let ⟨Z,m,u,h,f,tg⟩ := every_graph a
     ⟨Z,Finset.mem_filter.mpr ⟨m,tg.symm.trans e⟩,u,h,f⟩,
   fun ⟨_,m,_,h,⟨e⟩⟩ ↦
     have t := output hd hr m h
     ⟨Classify.iso_admissible e t.1,(tau_iso e).symm.trans t.2⟩⟩

theorem has_answer (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (answers w d r).Nonempty :=
  let ⟨P,a,t⟩ := attained w hd hr
  let ⟨Z,m,_⟩ := (exact (w := w) hd hr P.G).mp ⟨a,t.trans (best_eq w d r).symm⟩
  ⟨Z,m⟩

theorem solutions_exist (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    ∃ Z ∈ answers w d r,
      Admissible w d r (expand Z (trial Z d)).G ∧
      tau (expand Z (trial Z d)).G = best w d r :=
  let ⟨Z,m⟩ := has_answer w hd hr
  ⟨Z,m,output hd hr m (witness m)⟩

theorem pool_bound {Z : Code w} (m : Z ∈ pool w d r) :
    Z ∈ codeSpace w ∧ Z.1.length ≤ w ∧ (∀ A ∈ Z.1, Nat.card A.V ≤ 2*w + 2) :=
  have a := (pool_iff.mp m).1
  ⟨⟨template_in a,Set.mem_univ _⟩,len a,fun A hm ↦
    have b := member_run hm a.1
    (A.atom_size b.1).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (b.2.trans_eq a.2.2.1)) _)⟩

theorem compressed (L : List Net) (p : Flags) (c : Template w r L) :
    Nat.card (build L (floorVec p)).V ≤ 4*w + 2 :=
  have l := len c
  have a := base_bound L c.1
  have k := c.2.2.1
  have cnt : ∑ i ∈ Finset.range (L.length + 1), floorVec p i ≤ L.length + 1 :=
    (Finset.sum_le_sum (s := Finset.range (L.length + 1))
      (g := fun _ ↦ 1) fun i _ ↦
      (if b : p i = true then (if_pos b).le else (if_neg b).trans_le (Nat.zero_le _))).trans_eq
      ((Finset.card_eq_sum_ones _).symm.trans (Finset.card_range _))
  have size := (build L (floorVec p)).size_eq
  have height := (build_span L (floorVec p)).trans (span_sum L _)
  have cost := (build_mass L (floorVec p)).trans k
  by omega

end Rule
end Count25
