import Count25.Support

/- Distances of retained vertices. We keep both names of an identified vertex.
   The coordinates are the k+1 bridge slots, including fixed zero slots. -/
namespace G32
open SimpleGraph Count25 Count25.Layout Count25.Net
noncomputable section

def plus (x y : Vec) : Vec := fun i => x i + y i
def off : Flags := fun _ => false
def step (a : Flags) : Flags
  | 0 => true
  | i+1 => a i

def pay (n : ℕ) (a b : Flags) (x : Vec) :=
  ∑ i ∈ Finset.range n, if a i = b i then 0 else x i

theorem same (n : ℕ) (a : Flags) (x : Vec) : pay n a a x = 0 := by simp [pay]
theorem across (n : ℕ) (a : Flags) (x : Vec) :
    pay (n+1) off (step a) x = pay n off a (tail x) + x 0 := by
  unfold pay
  rw [Finset.sum_range_succ']
  simp [off, step, tail]
theorem after (n : ℕ) (a b : Flags) (x : Vec) :
    pay (n+1) (step a) (step b) x = pay n a b (tail x) := by
  unfold pay
  rw [Finset.sum_range_succ']
  simp [step, tail]
  rfl
theorem swap (n : ℕ) (a b : Flags) (x : Vec) :
    pay n a b x = pay n b a x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : a i = b i
  · rw [if_pos e,if_pos e.symm]
  · rw [if_neg e,if_neg (Ne.symm e)]

def embed (P : Net) : (k : ℕ) → P.V → (P.extend k).V
  | 0, v => v
  | k+1, v => (link.glue (P.extend k)).j (embed P k v)

theorem embZ (P : Net) (k : ℕ) : embed P k P.z = (P.extend k).z :=
  match k with
  | 0 => rfl
  | i+1 => congrArg (link.glue (P.extend i)).j (embZ P i)

theorem inside (P : Net) (k : ℕ) (u v : P.V) :
    (P.extend k).G.dist (embed P k u) (embed P k v) = P.G.dist u v :=
  match k with
  | 0 => rfl
  | i+1 => ((link.glue (P.extend i)).dist_right link.conn (P.extend i).conn _ _).trans
      (inside P i u v)

theorem depth (P : Net) (k : ℕ) (v : P.V) :
    (P.extend k).G.dist (P.extend k).o (embed P k v) = k + P.G.dist P.o v :=
  match k with
  | 0 => (Nat.zero_add _).symm
  | i+1 =>
    have h : (P.extend (i+1)).G.dist (P.extend (i+1)).o (embed P (i+1) v) =
        link.ht + (P.extend i).G.dist (P.extend i).o (embed P i v) :=
      (link.glue (P.extend i)).dist_cross link.conn (P.extend i).conn _ _
    by rw [h, link_ht, depth P i]; omega

theorem ends (P : Net) (k : ℕ) (h : k ≤ 1) (v : (P.extend k).V) :
    (P.extend k).o = v ∨ ∃ u, embed P k u = v := by
  match k with
  | 0 => exact .inr ⟨v,rfl⟩
  | 1 =>
    let g := link.glue P
    rcases g.cover v with ⟨u,hu⟩ | ⟨u,hu⟩
    · have two : ∀ i : link.V, i = link.o ∨ i = link.z :=
        Fin.forall_fin_two.mpr ⟨.inl rfl,.inr rfl⟩
      rcases two u with rfl|rfl
      · exact .inl hu
      · exact .inr ⟨P.o,g.meet.symm.trans hu⟩
    · exact .inr ⟨u,hu⟩
  | i+2 => omega

/-- The mask at each address records its side of each cut. Reflection of
    Good includes arbitrary prefixes and the endpoint in a possible suffix. -/
structure Frame (n : ℕ) (F : Vec → Net) where
  U : Type
  atV : ∀ x, U → (F x).V
  start : U
  stop : U
  side : U → Flags
  left : side start = off
  root : ∀ x, atV x start = (F x).o
  last : ∀ x, atV x stop = (F x).z
  rooted : ∀ x, (F x).Rooted
  cover : ∀ x, (∀ i, i < n → x i ≤ 1) → Function.Surjective (atV x)
  linear : ∀ x y u v,
    (F (plus x y)).G.dist (atV (plus x y) u) (atV (plus x y) v) =
    (F x).G.dist (atV x u) (atV x v) + pay n (side u) (side v) y
  reflect : ∀ x q d, q + (F x).ht ≤ d →
    (∀ u v, (F x).G.dist (atV x u) (atV x v) ≤ d) →
    (∀ u, (F x).G.dist (atV x u) (F x).z ≤ q + (F x).ht) → (F x).Good q d

def base : Frame 0 (fun _ => point) where
  U := point.V
  atV _ := id
  start := point.o
  stop := point.z
  side _ := off
  left := rfl
  root _ := rfl
  last _ := rfl
  rooted _ := pt_rooted
  cover _ _ := Function.surjective_id
  linear _ y u v := (congrArg (point.G.dist u v + ·) (same 0 off y)).symm
  reflect _ q d _ _ _ := pt_good q d

namespace Frame
variable {n : ℕ} {F : Vec → Net} (f : Frame n F)

theorem fromRoot (x y : Vec) (v : f.U) :
    (F (plus x y)).G.dist (F (plus x y)).o (f.atV (plus x y) v) =
    (F x).G.dist (F x).o (f.atV x v) + pay n off (f.side v) y := by
  have h := f.linear x y f.start v
  rw [f.root,f.root,f.left] at h
  exact h

def prepend (A : Net) (ha : A.Rooted) : Frame n (fun x => A.join (F x)) where
  U := A.V ⊕ f.U
  atV x := Sum.elim (A.glue (F x)).i (fun v => (A.glue (F x)).j (f.atV x v))
  start := .inl A.o
  stop := .inr f.stop
  side := Sum.elim (fun _ => off) f.side
  left := rfl
  root _ := rfl
  last x := congrArg (A.glue (F x)).j (f.last x)
  rooted x := A.join_rooted _ ha (f.rooted x)
  cover x b v := by
    rcases (A.glue (F x)).cover v with ⟨u,h⟩|⟨u,h⟩
    · exact ⟨.inl u,h⟩
    · obtain ⟨t,rfl⟩ := f.cover x b u
      exact ⟨.inr t,h⟩
  linear x y u v := by
    have cross : ∀ a b,
        (A.join (F (plus x y))).G.dist ((A.glue (F (plus x y))).i a)
          ((A.glue (F (plus x y))).j (f.atV (plus x y) b)) =
        (A.join (F x)).G.dist ((A.glue (F x)).i a) ((A.glue (F x)).j (f.atV x b)) +
          pay n off (f.side b) y := by
      intro a b
      have e : ∀ t : Vec, (A.join (F t)).G.dist ((A.glue (F t)).i a)
          ((A.glue (F t)).j (f.atV t b)) =
          A.G.dist a A.z + (F t).G.dist (F t).o (f.atV t b) :=
        fun t => (A.glue (F t)).dist_cross A.conn (F t).conn _ _
      rw [e,e,f.fromRoot, Nat.add_assoc]
    cases u <;> cases v
    · exact ((A.glue _).dist_left A.conn (F (plus x y)).conn _ _).trans
        (congrArg₂ Nat.add ((A.glue _).dist_left A.conn (F x).conn _ _).symm
          (same n off y).symm)
    · exact cross _ _
    · rw [dist_comm, dist_comm (G := (A.join (F x)).G), swap]
      exact cross _ _
    · exact ((A.glue _).dist_right A.conn (F (plus x y)).conn _ _).trans
        ((f.linear x y _ _).trans (congrArg (· + _) ((A.glue _).dist_right A.conn (F x).conn _ _).symm))
  reflect x q d bound sm back := by
    have h := A.join_ht (F x)
    apply A.join_good_in _ q d bound (f.rooted x)
    · constructor
      · exact fun u v => ((A.glue _).dist_left A.conn (F x).conn u v).symm.trans_le
          (sm (.inl u) (.inl v))
      · intro u
        have e : A.G.dist u A.z + (F x).ht ≤ q + (A.join (F x)).ht :=
          ((A.glue _).dist_cross A.conn (F x).conn u (F x).z).symm.trans_le (back (.inl u))
        omega
    · apply f.reflect x (q + A.ht) d (by omega)
      · exact fun u v => ((A.glue _).dist_right A.conn (F x).conn _ _).symm.trans_le
          (sm (.inr u) (.inr v))
      · intro u
        exact ((A.glue _).dist_right A.conn (F x).conn _ _).symm.trans_le
          ((back (.inr u)).trans_eq ((congrArg (q + ·) h).trans (Nat.add_assoc _ _ _).symm))

def gap : Frame (n+1) (fun x => (F (tail x)).extend (x 0)) where
  U := Option f.U
  atV x := fun a => match a with
    | none => ((F (tail x)).extend (x 0)).o
    | some u => embed (F (tail x)) (x 0) (f.atV (tail x) u)
  start := none
  stop := some f.stop
  side := fun a => match a with
    | none => off
    | some u => step (f.side u)
  left := rfl
  root _ := rfl
  last x := (congrArg (embed _ _) (f.last (tail x))).trans (embZ _ _)
  rooted x := (F (tail x)).ext_root (f.rooted _) _
  cover x b v := by
    rcases ends (F (tail x)) (x 0) (b 0 (Nat.succ_pos _)) v with h|⟨u,h⟩
    · exact ⟨none,h⟩
    · obtain ⟨t,rfl⟩ := f.cover (tail x) (fun i hi => b (i+1) (Nat.succ_lt_succ hi)) u
      exact ⟨some t,h⟩
  linear x y u v := by
    let M := fun (t : Vec) => (F (tail t)).extend (t 0)
    let pos := fun (t : Vec) (a : f.U) => embed (F (tail t)) (t 0) (f.atV (tail t) a)
    have cross : ∀ a, (M (plus x y)).G.dist (M (plus x y)).o (pos (plus x y) a) =
        (M x).G.dist (M x).o (pos x a) + pay (n+1) off (step (f.side a)) y := by
      intro a
      have e : ∀ t : Vec, (M t).G.dist (M t).o (pos t a) =
          t 0 + (F (tail t)).G.dist (F (tail t)).o (f.atV (tail t) a) :=
        fun t => depth _ _ _
      rw [e,e,across]
      have add : tail (plus x y) = plus (tail x) (tail y) := rfl
      rw [add,f.fromRoot]
      change (x 0 + y 0) + _ = _
      omega
    cases u with
    | none =>
      cases v with
      | none =>
        change (M (plus x y)).G.dist (M (plus x y)).o (M (plus x y)).o = (M x).G.dist (M x).o (M x).o + pay (n+1) off off y
        rw [dist_self,dist_self,same]
      | some b => exact cross b
    | some a =>
      cases v with
      | none =>
        change (M (plus x y)).G.dist (pos (plus x y) a) (M (plus x y)).o =
          (M x).G.dist (pos x a) (M x).o + pay (n+1) (step (f.side a)) off y
        rw [dist_comm,dist_comm (G := (M x).G),swap]
        exact cross a
      | some b =>
        exact (inside (F (tail (plus x y))) _ _ _).trans
          ((f.linear (tail x) (tail y) a b).trans
            (congrArg₂ Nat.add (inside (F (tail x)) _ _ _).symm (after n _ _ y).symm))
  reflect x q d bound sm back := by
    let P := F (tail x)
    have h := P.ext_ht (x 0)
    apply (P.ext_good (f.rooted _) _ q d bound).mpr
    apply f.reflect (tail x) (q+x 0) d
    · exact ((Nat.add_assoc _ _ _).trans (congrArg (q + ·) h.symm)).trans_le bound
    · exact fun a b => (inside P (x 0) _ _).symm.trans_le (sm (some a) (some b))
    · intro a
      have e := inside P (x 0) (f.atV (tail x) a) P.z
      rw [embZ] at e
      exact e.symm.trans_le ((back (some a)).trans_eq
        ((congrArg (q + ·) h).trans (Nat.add_assoc _ _ _).symm))
end Frame

def chart (L : List Net) (c : Clean L) : Frame (L.length+1) (build L) :=
  match L with
  | [] => base.gap
  | A :: T => ((chart T c.2.2).prepend A c.1.1).gap

def freeSum (n : ℕ) (a b : Flags) (x : Vec) :=
  ∑ i ∈ Finset.range n, if a i = b i then x i else 0

theorem splitPay (n : ℕ) (a b : Flags) (x : Vec) :
    pay n a b x + freeSum n a b x = ∑ i ∈ Finset.range n, x i := by
  unfold pay freeSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases e : a i = b i <;> simp [e]

/-- Complement rows (1) on the actual compressed metric. -/
def Pairs {n : ℕ} {F : Vec → Net} (f : Frame n F) (b x : Vec) :=
  ∀ u v, (F b).G.dist (f.atV b u) (f.atV b v) - (F b).ht ≤
    freeSum n (f.side u) (f.side v) x

theorem diameter {n : ℕ} {F : Vec → Net} (f : Frame n F) (b x : Vec) (d : ℕ)
    (height : (F (plus b x)).ht = d) (total : (F b).ht + ∑ i ∈ Finset.range n, x i = d) :
    Pairs f b x ↔ (F (plus b x)).G.diam = d := by
  let P := F (plus b x)
  have row : ∀ u v, (F b).G.dist (f.atV b u) (f.atV b v) - (F b).ht ≤
      freeSum n (f.side u) (f.side v) x ↔
      P.G.dist (f.atV (plus b x) u) (f.atV (plus b x) v) ≤ d := by
    intro u v
    have e := splitPay n (f.side u) (f.side v) x
    dsimp only [P]
    rw [f.linear]
    omega
  have hh : 0 + P.ht = d := (Nat.zero_add _).trans height
  constructor
  · intro a
    have small := fun u v => (row u v).mp (a u v)
    have ok := f.reflect (plus b x) 0 d hh.le small (fun u =>
      ((congrArg (P.G.dist (f.atV (plus b x) u)) (f.last (plus b x))).symm.trans_le
       (small u f.stop)).trans_eq hh.symm)
    exact (P.whole.mpr ((congrArg (P.Good 0) height).mpr ok)).trans height
  · intro e u v
    exact (row u v).mpr (((P.whole.mp (e.trans height.symm)).1 _ _).trans_eq height)

theorem addSpan (L : List Net) (b x : Vec) :
    span L (plus b x) = span L b + ∑ i ∈ Finset.range (L.length+1), x i := by
  rw [span_sum L (plus b x),span_sum L b]
  unfold plus
  rw [Finset.sum_add_distrib,Nat.add_assoc]

theorem compressedCover (L : List Net) (c : Clean L) (p : Flags) :
    Function.Surjective ((chart L c).atV (floorVec p)) :=
  (chart L c).cover _ (fun i _ => by unfold floorVec; split <;> omega)

theorem rows_eq (L : List Net) (c : Clean L) (b x : Vec) (d : ℕ)
    (total : span L b + ∑ i ∈ Finset.range (L.length+1), x i = d) :
    Pairs (chart L c) b x ↔ Rows L (plus b x) 0 d := by
  have ht := (addSpan L b x).trans total
  exact (diameter (chart L c) b x d ((build_span _ _).trans ht)
    ((congrArg (· + _) (build_span L b)).trans total)).trans
    (rows_iff_diam _ _ _ c ht).symm
end
end G32
