import Retained
import Publication

namespace G32
open SimpleGraph Count25 Count25.Layout Count25.Rule
noncomputable section

def Active (L : List Net) (p : Flags) (x : Vec) : Prop :=
  ∀ i, i ≤ L.length → p i = false → x i = 0

theorem signLift (L : List Net) (p : Flags) (x : Vec) (a : Active L p x) :
    Signs L p (plus (floorVec p) x) := by
  apply sign_of
  intro i hi
  have h := a i hi
  unfold plus floorVec
  cases e : p i <;> simp_all

theorem spanZero (L : List Net) (p : Flags) (x : Vec) (s : Signs L p x)
    (z : span L (floorVec p) = 0) : span L x = 0 := by
  have h : ∀ i, i ≤ L.length → floorVec p i = 0 → x i = 0 := by
    intro i hi zero
    apply Nat.eq_zero_of_not_pos
    intro pos
    have he := (sign_get _ _ _ s i hi).mpr pos
    simp [floorVec,he] at zero
  rw [span_sum] at z ⊢
  have e : ∑ i ∈ Finset.range (L.length + 1), x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have le : floorVec p i ≤ ∑ j ∈ Finset.range (L.length+1), floorVec p j :=
      Finset.single_le_sum (f := floorVec p) (fun _ _ => Nat.zero_le _) hi
    exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by omega)
  omega

theorem permitLift (L : List Net) (p : Flags) (x : Vec) (s : Signs L p x)
    (m : Permit L (floorVec p)) : Permit L x :=
  match L with
  | [] => trivial
  | _ :: T => ⟨m.1.imp_right (spanZero T (next p) (tail x) s.2),
    permitLift T (next p) (tail x) s.2 m.2⟩

/-- The fourth conjunct is exactly (1). The first two encode the allowable
    marks and the requirement that any wide terminal layer ends the graph. -/
def X (L : List Net) (c : Clean L) (p : Flags) (d : ℕ) (x : Vec) : Prop :=
  Active L p x ∧ Permit L (floorVec p) ∧
  span L (floorVec p) + ∑ i ∈ Finset.range (L.length+1), x i = d ∧
  Pairs (chart L c) (floorVec p) x

theorem X_iff (L : List Net) (c : Clean L) (p : Flags) (d : ℕ) (x : Vec) :
    X L c p d x ↔ Active L p x ∧ Fits L (plus (floorVec p) x) d := by
  constructor
  · rintro ⟨a,m,t,h⟩
    exact ⟨a,(addSpan _ _ _).trans t,permitLift _ _ _ (signLift _ _ _ a) m,
      (rows_eq L c _ _ d t).mp h⟩
  · rintro ⟨a,t,m,h⟩
    have e := (addSpan _ _ _).symm.trans t
    exact ⟨a,floor_permit _ _ _ (signLift _ _ _ a) m,e,(rows_eq L c _ _ d e).mpr h⟩

variable {w d r : ℕ} {Z : Code w}

def extra (p : Flags) (y : Vec) : Vec := fun i => y i - floorVec p i

theorem recover (L : List Net) (p : Flags) (y : Vec) (s : Signs L p y) :
    Active L p (extra p y) ∧ ∀ i, i ≤ L.length → plus (floorVec p) (extra p y) i = y i := by
  constructor
  · intro i hi e
    have h := sign_get L p y s i hi
    simp [e] at h
    simp [extra,h]
  · intro i hi
    have h := sign_get L p y s i hi
    apply Nat.add_sub_of_le
    unfold floorVec
    split
    · exact h.mp ‹p i = true›
    · exact Nat.zero_le _

theorem restore (c : Template w r Z.1) {u : Rule.Lengths w} (m : Member Z d u) :
    let p := flags Z.2
    let x := extra p (vec u)
    X Z.1 c.1 p d x ∧ build Z.1 (plus (floorVec p) x) = expand Z u := by
  have h := recover _ _ _ m.1
  exact ⟨(X_iff _ _ _ _ _).mpr ⟨h.1,(fit_coords _ _ _ _ h.2).mpr m.2⟩,
    (relevant _ _ _ h.2).1⟩

theorem encodeX (c : Template w r Z.1) {x : Vec} (h : X Z.1 c.1 (flags Z.2) d x) :
    ∃ u, Member Z d u ∧ expand Z u = build Z.1 (plus (floorVec (flags Z.2)) x) := by
  let y := plus (floorVec (flags Z.2)) x
  have f := (X_iff _ _ _ _ _).mp h
  exact ⟨restrict w y,truncate (len c) (signLift _ _ _ f.1) f.2,
    (relevant Z.1 _ _ (cut_agree y (len c))).1.symm⟩

theorem oneTest (c : Template w r Z.1) :
    (∃ x, X Z.1 c.1 (flags Z.2) d x) ↔ Member Z d (Rule.trial Z d) := by
  rw [← Rule.nonempty_iff c]
  exact ⟨fun ⟨_,a⟩ => let ⟨u,m,_⟩ := encodeX c a; ⟨u,m⟩,
    fun ⟨_,m⟩ => ⟨_,(restore c m).1⟩⟩

theorem trees (L : List Net) (p : Flags) (x : Vec) :
    tau (build L (plus (floorVec p) x)).G = tau (build L (floorVec p)).G :=
  (build_weight _ _).trans (build_weight _ _).symm

/-- Exact classification using the compressed score and *all* complement rows.
    There is no trial-length restriction on the isomorphism witness. -/
theorem allTies (hd : 3 ≤ d) (hr : 4 ≤ r) {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = best w d r ↔
    ∃ (Z : Code w) (c : Template w r Z.1) (x : Vec),
      X Z.1 c.1 (flags Z.2) d x ∧
      tau (build Z.1 (floorVec (flags Z.2))).G = best w d r ∧
      Nonempty ((build Z.1 (plus (floorVec (flags Z.2)) x)).G ≃g G) := by
  rw [Rule.exact hd hr G]
  constructor
  · rintro ⟨Z,h,u,m,e⟩
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp h
    have c := (pool_iff.mp mem).1
    have a := restore c m
    exact ⟨Z,c,_,a.1,(build_weight _ _).trans eq,
      (congrArg (fun P : Net => Nonempty (P.G ≃g G)) a.2).mpr e⟩
  · rintro ⟨Z,c,x,a,t,e⟩
    obtain ⟨u,m,b⟩ := encodeX c a
    exact ⟨Z,Finset.mem_filter.mpr ⟨pool_iff.mpr ⟨c,u,m⟩,(build_weight _ _).symm.trans t⟩,
      u,m,(congrArg (fun P : Net => Nonempty (P.G ≃g G)) b).mpr e⟩

/-- A genuine width 121 template, d = 3, no marked gaps. The trial
    has an extra bridge at the right and must be rejected by Member. -/
theorem boundary :
    ∃ P : Net, Template 1 4 [P] ∧ Classify.one P ∧ P.ht = 2 ∧
      let Z : Code 1 := ([P],fun _ => false)
      vec (Rule.trial Z 3) 0 = 0 ∧ vec (Rule.trial Z 3) 1 = 1 ∧
      ¬ Signs Z.1 (flags Z.2) (vec (Rule.trial Z 3)) ∧ ¬ ∃ u, Member Z 3 u := by
  obtain ⟨Q,a,t⟩ := (Classify.first (d := 3) (r := 4) le_rfl le_rfl).attained
  obtain ⟨L,y,c,h,_,e⟩ := Layout.complete a
  obtain ⟨P,rfl,b⟩ := (Classify.one_upper 3 4 L y c h).2 (e.symm.trans t)
  have hp := (Classify.std_one b).ht
  let Z : Code 1 := ([P],fun _ => false)
  have v : vec (Rule.trial Z 3) 1 = 1 := by
    change 3 - P.ht = 1
    rw [hp]
  have no : ¬ Signs Z.1 (flags Z.2) (vec (Rule.trial Z 3)) := by
    intro s
    have f : flags Z.2 1 = true := (sign_get _ _ _ s 1 le_rfl).mpr (Nat.zero_lt_one.trans_eq v.symm)
    exact Bool.false_ne_true f
  exact ⟨P,c,b,hp,rfl,v,no,fun h' => no ((Rule.nonempty_iff (Z := Z) c).mp h').1⟩

theorem accepted (c : Template w r Z.1) (m : ∃ u, Member Z d u) :
    Signs Z.1 (flags Z.2) (vec (Rule.trial Z d)) := ((Rule.nonempty_iff c).mp m).1
end
end G32
