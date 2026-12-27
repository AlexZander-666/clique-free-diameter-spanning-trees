import Count25.Front

/-! # Exact nonemptiness with each singleton interval type fixed -/

open SimpleGraph
namespace Count25
namespace Layout

abbrev Flags := ℕ → Bool
def next (p : Flags) : Flags := fun i ↦ p (i+1)
def floorVec (p : Flags) : Vec := fun i ↦ if p i then 1 else 0

/-- False is one common singleton; true is a positive chain, possibly just one edge. -/
def Signs : List Net → Flags → Vec → Prop
  | [], p, x => (p 0 = true ↔ 0 < x 0)
  | _ :: L, p, x => (p 0 = true ↔ 0 < x 0) ∧ Signs L (next p) (tail x)

theorem floor_sign (L : List Net) (p : Flags) : Signs L p (floorVec p) :=
  have first : p 0 = true ↔ 0 < floorVec p 0 :=
    if e : p 0 = true then iff_of_true e ((Nat.zero_lt_succ 0).trans_eq (if_pos e).symm)
    else iff_of_false e (fun h ↦ Nat.lt_irrefl _ (h.trans_eq (if_neg e)))
  match L with
  | [] => first
  | _ :: T => ⟨first,floor_sign T (next p)⟩

theorem floor_le (L : List Net) (p : Flags) (x : Vec) (s : Signs L p x) :
    span L (floorVec p) ≤ span L x :=
  have f : (p 0 = true ↔ 0 < x 0) → floorVec p 0 ≤ x 0 := fun h ↦
    if e : p 0 = true then (if_pos e).trans_le (h.mp e)
    else (if_neg e).trans_le (Nat.zero_le _)
  match L with
  | [] => f s
  | A :: T => Nat.add_le_add (f s.1)
      (Nat.add_le_add_left (floor_le T (next p) (tail x) s.2) A.ht)

theorem floor_permit (L : List Net) (p : Flags) (x : Vec) (s : Signs L p x) (u : Permit L x) :
    Permit L (floorVec p) :=
  match L with
  | [] => trivial
  | _ :: T => ⟨u.1.imp_right (fun z ↦ Nat.eq_zero_of_le_zero
      ((floor_le T (next p) (tail x) s.2).trans_eq z)),floor_permit T (next p) (tail x) s.2 u.2⟩

theorem next_prefix (A : Net) (T : List Net) (p : Flags) (x : Vec) (q q' : ℕ)
    (s : Signs T (next p) (tail x))
    (e : q + span (A :: T) x = q' + span (A :: T) (floorVec p)) :
    q + x 0 ≤ q' + floorVec p 0 :=
  have u := floor_le T (next p) (tail x) s
  have eq : q + x 0 + A.ht + span T (tail x) =
      q' + floorVec p 0 + A.ht + span T (floorVec (next p)) :=
    (unroll _ _ _ _).symm.trans (e.trans (unroll _ _ _ _))
  by omega


theorem floor_rows (L : List Net) (p : Flags) (x : Vec) (q q' d : ℕ)
    (s : Signs L p x) (a : Rows L x q d)
    (e : q + span L x = q' + span L (floorVec p)) :
    Rows L (floorVec p) q' d :=
  match L with
  | [] => trivial
  | A :: T =>
    have eq := (unroll _ _ _ _).symm.trans (e.trans (unroll _ _ _ _))
    ⟨right_shift (next_prefix A T p x q q' s.2 e) a.1,
      floor_rows T (next p) (tail x) _ _ d s.2 a.2 eq⟩

/-- Do not move a bridge into a gap that was required to be zero. -/
noncomputable def fill : List Net → Flags → ℕ → Vec
  | [], _, m => push m nilVec
  | A :: L, p, m =>
    if p 0 then push (m - (A.ht + span L (floorVec (next p)))) (floorVec (next p))
    else push 0 (fill L (next p) (m - A.ht))

def Pass (L : List Net) (p : Flags) (x : Vec) (q d : ℕ) : Prop :=
  Signs L p x ∧ Permit L x ∧ Rows L x q d

theorem excess_first (A : Net) (T : List Net) (p : Flags) (x : Vec)
    (s : Signs T (next p) (tail x)) :
    let b := span (A :: T) x - (A.ht + span T (floorVec (next p)))
    x 0 ≤ b ∧ b + (A.ht + span T (floorVec (next p))) = span (A :: T) x :=
  have u := floor_le T (next p) (tail x) s
  have e : span (A :: T) x = x 0 + (A.ht + span T (tail x)) := rfl
  by omega


theorem fill_yes (A : Net) (T : List Net) (p : Flags) (x : Vec) (q d : ℕ)
    (pos : p 0 = true) (h : Pass (A :: T) p x q d) :
    let m := span (A :: T) x
    let y := fill (A :: T) p m
    span (A :: T) y = m ∧ Pass (A :: T) p y q d :=
  let m := span (A :: T) x
  let z := floorVec (next p)
  let b := m - (A.ht + span T z)
  let y := push b z
  have u := excess_first A T p x h.1.2
  have total : span (A :: T) y = m := u.2
  have pe : Permit (A :: T) y := floor_permit _ _ _ h.1 h.2.1
  have si : Signs (A :: T) p y :=
    ⟨iff_of_true pos ((h.1.1.mp pos).trans_le u.1),floor_sign T (next p)⟩
  have e : q + x 0 + A.ht + span T (tail x) = q + b + A.ht + span T z :=
    (unroll A T x q).symm.trans
      ((congrArg (q + ·) total.symm).trans (unroll A T y q))
  have row : Rows (A :: T) y q d :=
    ⟨right_shift (Nat.add_le_add_left u.1 q) h.2.2.1,
     floor_rows T (next p) (tail x) _ _ d h.1.2 h.2.2.2 e⟩
  have f : fill (A :: T) p m = y := if_pos pos
  (congrArg (fun t ↦ span (A :: T) t = m ∧ Pass (A :: T) p t q d) f).mpr
    ⟨total,si,pe,row⟩

theorem zero_remainder (A : Net) (T : List Net) (x : Vec) (z : x 0 = 0) :
    span (A :: T) x - A.ht = span T (tail x) :=
  have eq : span (A :: T) x = A.ht + span T (tail x) :=
    (congrArg (· + (A.ht + span T (tail x))) z).trans (Nat.zero_add _)
  (congrArg (· - A.ht) eq).trans (Nat.add_sub_cancel_left _ _)


theorem fill_spec (L : List Net) (p : Flags) (x : Vec) (q d : ℕ) (h : Pass L p x q d) :
    let m := span L x
    let y := fill L p m
    span L y = m ∧ Pass L p y q d :=
  match L with
  | [] => ⟨rfl,h.1,trivial,trivial⟩
  | A :: T =>
    if pos : p 0 = true then fill_yes A T p x q d pos h
    else
      have zx : x 0 = 0 := Nat.eq_zero_of_not_pos (mt h.1.1.mpr pos)
      let m := span (A :: T) x
      let z := fill T (next p) (span T (tail x))
      let y := push 0 z
      have sub : span T z = span T (tail x) ∧ Pass T (next p) z (q + x 0 + A.ht) d :=
        fill_spec T (next p) (tail x) _ d ⟨h.1.2,h.2.1.2,h.2.2.2⟩
      have total : span (A :: T) y = m :=
        congrArg₂ Nat.add zx.symm (congrArg (A.ht + ·) sub.1)
      have sig : Signs (A :: T) p y := ⟨iff_of_false pos (Nat.lt_irrefl _),sub.2.1⟩
      have pe : Permit (A :: T) y :=
        ⟨h.2.1.1.imp_right (fun e ↦ sub.1.trans e),sub.2.2.1⟩
      have ro : Rows (A :: T) y q d :=
        ⟨(congrArg (fun i ↦ A.Good (q+i) d) zx).mp h.2.2.1,
          (congrArg (fun i ↦ Rows T z (q+i+A.ht) d) zx).mp sub.2.2.2⟩
      have f : fill (A :: T) p m = y :=
        (if_neg pos).trans (congrArg (fun i ↦ push 0 (fill T (next p) i))
          (zero_remainder A T x zx))
      (congrArg (fun t ↦ span (A :: T) t = m ∧ Pass (A :: T) p t q d) f).mpr
        ⟨total,sig,pe,ro⟩

/-- This is a complete test for one fixed assignment of zero/positive interval types.
It still returns the original predicate, not only the test vector. -/
theorem fixed_iff (L : List Net) (p : Flags) (d : ℕ) :
    (∃ x, Signs L p x ∧ Fits L x d) ↔ Signs L p (fill L p d) ∧ Fits L (fill L p d) d :=
  ⟨fun ⟨x,s,e,h,r⟩ ↦
    have m := fill_spec L p x 0 d ⟨s,h,r⟩
    (congrArg (fun j ↦ Signs L p (fill L p j) ∧ Fits L (fill L p j) j) e).mp
      ⟨m.2.1,m.1,m.2.2.1,(congrArg (Rows L (fill L p (span L x)) 0) e).mpr m.2.2.2⟩,
    fun h ↦ ⟨_,h⟩⟩

end Layout
end Count25
