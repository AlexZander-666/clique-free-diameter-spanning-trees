import Count25.Shapes1
import Count25.Shapes2
import Count25.Shapes3

/-! # One-run bounds on arbitrary vertex types, with full equality restrictions. -/

namespace Count25.Classify
open Count25.Net Count25.Local SimpleGraph

theorem below {A : Net} {a b : ℕ} {W : Net → Prop} (h : tau A.G ≤ a) (lt : a < b) :
    Limit A b W :=
  ⟨h.trans lt.le,fun e ↦ ((h.trans_lt lt).ne e).elim⟩

theorem widen {A : Net} {b : ℕ} {W R : Net → Prop}
    (h : Limit A b W) (f : W A → R A) : Limit A b R :=
  ⟨h.1,fun e ↦ f (h.2 e)⟩

/-- No restriction on G in the full-band bounds. -/
theorem vacuousFree (A : Net) : A.G.CliqueFree (Nat.card A.V + 1) :=
  letI := Fintype.ofFinite A.V
  cliqueFree_of_card_lt (Nat.card_eq_fintype_card.symm.trans_lt (Nat.lt_succ_self _))

def one (A : Net) : Prop := Hit win_121_4 A

theorem bound_one (A : Net) (ha : A.Atom) (c : A.cost = 1) :
    Limit A 8 one :=
  (shapes1 A ha c).elim
    (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_12_4 G a)) (of_decide_eq_true rfl))
    (fun p ↦ profile_limit p (vacuousFree A) (fun G a _ ↦ upper_121_4 G a) (of_decide_eq_true rfl))

def twoK4 (A : Net) : Prop := Hit win_1221_4 A

theorem bound_twoK4 (A : Net) (ha : A.Atom) (c : A.cost = 2) (hf : A.G.CliqueFree 4) :
    Limit A 60 twoK4 :=
  (shapes2 A ha c).elim
    (fun p ↦ below (profile_bound p hf upper_122_4) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ profile_limit p hf upper_1221_4 (of_decide_eq_true rfl))
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p hf upper_13_4) (of_decide_eq_true rfl))
        (fun p ↦ below (profile_bound p hf upper_131_4) (of_decide_eq_true rfl))))

def twoFull (A : Net) : Prop := Hit win_1221_5 A

theorem bound_twoFull (A : Net) (ha : A.Atom) (c : A.cost = 2) :
    Limit A 100 twoFull :=
  (shapes2 A ha c).elim
    (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_122_5 G a)) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ profile_limit p (vacuousFree A) (fun G a _ ↦ upper_1221_5 G a) (of_decide_eq_true rfl))
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_13_5 G a)) (of_decide_eq_true rfl))
        (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_131_5 G a)) (of_decide_eq_true rfl))))

def shortK4 (A : Net) : Prop := Hit win_1231_4 A ∨ Hit win_1321_4 A

theorem bound_shortK4 (A : Net) (ha : A.Atom) (c : A.cost = 3) (hf : A.G.CliqueFree 4) (cap : A.ht ≤ 3) :
    Limit A 576 shortK4 :=
  (shapes3 A ha c).elim
    (fun p ↦ below (profile_bound p hf upper_1222_4) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ (Nat.not_succ_le_self 3 (p.1.symm.trans_le cap)).elim)
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p hf upper_123_4) (of_decide_eq_true rfl))
        (fun rest ↦ rest.elim
          (fun p ↦ widen (profile_limit p hf upper_1231_4 (of_decide_eq_true rfl)) Or.inl)
          (fun rest ↦ rest.elim
            (fun p ↦ below (profile_bound p hf upper_132_4) (of_decide_eq_true rfl))
            (fun rest ↦ rest.elim
              (fun p ↦ widen (profile_limit p hf upper_1321_4 (of_decide_eq_true rfl)) Or.inr)
              (fun rest ↦ rest.elim
                (fun p ↦ below (profile_bound p hf upper_14_4) (of_decide_eq_true rfl))
                (fun p ↦ below (profile_bound p hf upper_141_4) (of_decide_eq_true rfl))))))))

def longK4 (A : Net) : Prop := Hit win_12221_4 A

theorem bound_longK4 (A : Net) (ha : A.Atom) (c : A.cost = 3) (hf : A.G.CliqueFree 4) :
    Limit A 800 longK4 :=
  (shapes3 A ha c).elim
    (fun p ↦ below (profile_bound p hf upper_1222_4) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ profile_limit p hf upper_12221_4 (of_decide_eq_true rfl))
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p hf upper_123_4) (of_decide_eq_true rfl))
        (fun rest ↦ rest.elim
          (fun p ↦ below (profile_bound p hf upper_1231_4) (of_decide_eq_true rfl))
          (fun rest ↦ rest.elim
            (fun p ↦ below (profile_bound p hf upper_132_4) (of_decide_eq_true rfl))
            (fun rest ↦ rest.elim
              (fun p ↦ below (profile_bound p hf upper_1321_4) (of_decide_eq_true rfl))
              (fun rest ↦ rest.elim
                (fun p ↦ below (profile_bound p hf upper_14_4) (of_decide_eq_true rfl))
                (fun p ↦ below (profile_bound p hf upper_141_4) (of_decide_eq_true rfl))))))))

def shortK5 (A : Net) : Prop := Hit win_1231_5 A ∨ Hit win_1321_5 A

theorem bound_shortK5 (A : Net) (ha : A.Atom) (c : A.cost = 3) (hf : A.G.CliqueFree 5) (cap : A.ht ≤ 3) :
    Limit A 864 shortK5 :=
  (shapes3 A ha c).elim
    (fun p ↦ below (profile_bound p hf (fun G a _ ↦ upper_1222_5 G a)) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ (Nat.not_succ_le_self 3 (p.1.symm.trans_le cap)).elim)
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p hf upper_123_5) (of_decide_eq_true rfl))
        (fun rest ↦ rest.elim
          (fun p ↦ widen (profile_limit p hf upper_1231_5 (of_decide_eq_true rfl)) Or.inl)
          (fun rest ↦ rest.elim
            (fun p ↦ below (profile_bound p hf upper_132_5) (of_decide_eq_true rfl))
            (fun rest ↦ rest.elim
              (fun p ↦ widen (profile_limit p hf upper_1321_5 (of_decide_eq_true rfl)) Or.inr)
              (fun rest ↦ rest.elim
                (fun p ↦ below (profile_bound p hf upper_14_5) (of_decide_eq_true rfl))
                (fun p ↦ below (profile_bound p hf upper_141_5) (of_decide_eq_true rfl))))))))

def longK5 (A : Net) : Prop := Hit win_12221_5 A

theorem bound_longK5 (A : Net) (ha : A.Atom) (c : A.cost = 3) (hf : A.G.CliqueFree 5) :
    Limit A 1200 longK5 :=
  (shapes3 A ha c).elim
    (fun p ↦ below (profile_bound p hf (fun G a _ ↦ upper_1222_5 G a)) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ profile_limit p hf (fun G a _ ↦ upper_12221_5 G a) (of_decide_eq_true rfl))
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p hf upper_123_5) (of_decide_eq_true rfl))
        (fun rest ↦ rest.elim
          (fun p ↦ below (profile_bound p hf upper_1231_5) (of_decide_eq_true rfl))
          (fun rest ↦ rest.elim
            (fun p ↦ below (profile_bound p hf upper_132_5) (of_decide_eq_true rfl))
            (fun rest ↦ rest.elim
              (fun p ↦ below (profile_bound p hf upper_1321_5) (of_decide_eq_true rfl))
              (fun rest ↦ rest.elim
                (fun p ↦ below (profile_bound p hf upper_14_5) (of_decide_eq_true rfl))
                (fun p ↦ below (profile_bound p hf upper_141_5) (of_decide_eq_true rfl))))))))

def threeFull (A : Net) : Prop := Hit win_1231_6 A ∨ Hit win_1321_6 A

theorem bound_threeFull (A : Net) (ha : A.Atom) (c : A.cost = 3) :
    Limit A 1296 threeFull :=
  (shapes3 A ha c).elim
    (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_1222_5 G a)) (of_decide_eq_true rfl))
    (fun rest ↦ rest.elim
      (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_12221_5 G a)) (of_decide_eq_true rfl))
      (fun rest ↦ rest.elim
        (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_123_6 G a)) (of_decide_eq_true rfl))
        (fun rest ↦ rest.elim
          (fun p ↦ widen (profile_limit p (vacuousFree A) (fun G a _ ↦ upper_1231_6 G a) (of_decide_eq_true rfl)) Or.inl)
          (fun rest ↦ rest.elim
            (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_132_6 G a)) (of_decide_eq_true rfl))
            (fun rest ↦ rest.elim
              (fun p ↦ widen (profile_limit p (vacuousFree A) (fun G a _ ↦ upper_1321_6 G a) (of_decide_eq_true rfl)) Or.inr)
              (fun rest ↦ rest.elim
                (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_14_6 G a)) (of_decide_eq_true rfl))
                (fun p ↦ below (profile_bound p (vacuousFree A) (fun G a _ ↦ upper_141_6 G a)) (of_decide_eq_true rfl))))))))

end Count25.Classify
