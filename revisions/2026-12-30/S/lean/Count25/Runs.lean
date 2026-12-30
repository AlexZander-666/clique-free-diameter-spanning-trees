import Count25.Family

/-! # Combining the run bounds without losing ties -/

open SimpleGraph
namespace Count25
namespace Classify

open Net Layout Local
variable {A B C : Net} {L : List Net} {t w d r : ℕ} {F : List Net → Prop} {W : Net → Prop}

theorem cap (L : List Net) (x : Vec) (fit : Fits L x d) : span L nilVec ≤ d :=
  (min_span L x).trans_eq fit.1

theorem solo_weight (A : Net) : weight [A] = tau A.G := Nat.mul_one _

theorem pair_weight (A B : Net) : weight [A,B] = tau A.G * tau B.G :=
  congrArg (tau A.G * ·) (solo_weight B)

theorem triple_weight (A B C : Net) :
    weight [A,B,C] = tau A.G * (tau B.G * tau C.G) :=
  congrArg (tau A.G * ·) (pair_weight B C)

theorem solo_span (A : Net) : span [A] nilVec = A.ht := Nat.zero_add _

theorem pair_span (A B : Net) : span [A,B] nilVec = A.ht + B.ht :=
  (Nat.zero_add _).trans (congrArg (A.ht + ·) (solo_span B))

theorem solo_list (h : Limit A t W) : ListLimit [A] t (Solo W) :=
  ⟨(solo_weight A).trans_le h.1,
    fun e ↦ ⟨A,rfl,h.2 ((solo_weight A).symm.trans e)⟩⟩

theorem strict_list {b : ℕ} (h : weight L ≤ b) (lt : b < t) : ListLimit L t F :=
  have sm := h.trans_lt lt
  ⟨sm.le,fun e ↦ (sm.ne e).elim⟩

theorem zero_upper (d r : ℕ) : Upper 0 d r 1 Empty :=
  fun L _ c _ ↦
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((length_le L c.1).trans_eq c.2.2.1))
    (congrArg (fun T ↦ ListLimit T 1 Empty) e).mpr ⟨le_rfl,fun _ ↦ rfl⟩

theorem no_long {k : ℕ} (c : Template k r L) (bad : k < L.length) : False :=
  (Nat.not_lt_of_ge ((length_le L c.1).trans_eq c.2.2.1)) bad

theorem one_upper (d r : ℕ) : Upper 1 d r 8 (Solo one) :=
  fun L _ c _ ↦ match L with
  | [] => (Nat.zero_ne_one c.2.2.1).elim
  | [A] => solo_list (bound_one A c.1.1 c.2.2.1)
  | _ :: _ :: _ => (no_long c (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))).elim

theorem cost_pair2 (c : Template 2 r [A,B]) : A.cost = 1 ∧ B.cost = 1 :=
  have e : A.cost + B.cost = 2 := c.2.2.1
  have a := c.1.2.1
  have b := c.1.2.2.2.1
  by omega


theorem pair_upper (c : Template 2 r [A,B]) : ListLimit [A,B] 64 Double :=
  have e := cost_pair2 c
  have a := bound_one A c.1.1 e.1
  have b := bound_one B c.1.2.2.1 e.2
  ⟨(pair_weight _ _).trans_le (Nat.mul_le_mul a.1 b.1),
    fun eq ↦
      have p : tau A.G * tau B.G = 64 := (pair_weight A B).symm.trans eq
      have x : tau A.G = 8 := le_antisymm a.1 (Nat.le_of_not_lt fun lt ↦
        (of_decide_eq_true (show decide (¬64 ≤ 7 * 8) = true from rfl))
          (p.symm.trans_le (Nat.mul_le_mul (Nat.le_of_lt_succ lt) b.1)))
      have y : tau B.G = 8 := le_antisymm b.1 (Nat.le_of_not_lt fun lt ↦
        (of_decide_eq_true (show decide (¬64 ≤ 8 * 7) = true from rfl))
          (p.symm.trans_le (Nat.mul_le_mul a.1 (Nat.le_of_lt_succ lt))))
      ⟨A,B,rfl,a.2 x,b.2 y⟩⟩

theorem end_one (a : A.Atom) (c : A.cost = 1) (h : A.ht < 2) : tau A.G ≤ 3 :=
  (shapes1 A a c).elim
    (fun p ↦ profile_bound p (vacuousFree A) (fun G b _ ↦ upper_12_4 G b))
    (fun p ↦ (h.ne p.1).elim)

theorem pair_d3 (c : Template 2 r [A,B]) (small : span [A,B] nilVec ≤ 3) :
    weight [A,B] ≤ 24 :=
  have e := cost_pair2 c
  have a := bound_one A c.1.1 e.1
  have b := bound_one B c.1.2.2.1 e.2
  have low : A.ht < 2 ∨ B.ht < 2 :=
    or_iff_not_imp_left.mpr fun ha ↦ Nat.lt_of_not_ge fun hb ↦
      Nat.not_succ_le_self 3 ((Nat.add_le_add (Nat.le_of_not_lt ha) hb).trans
        ((pair_span A B).symm.trans_le small))
  (pair_weight _ _).trans_le (low.elim
    (fun h ↦ Nat.mul_le_mul (end_one c.1.1 e.1 h) b.1)
    (fun h ↦ Nat.mul_le_mul a.1 (end_one c.1.2.2.1 e.2 h)))

theorem two_upper (oneA : ∀ P : Net, P.Atom → P.cost = 2 → P.G.CliqueFree r →
      ListLimit [P] t F)
    (both : ∀ A B : Net, Template 2 r [A,B] → span [A,B] nilVec ≤ d →
      ListLimit [A,B] t F) :
    Upper 2 d r t F :=
  fun L x c fit ↦ match L with
  | [] => (Nat.zero_ne_add_one _ c.2.2.1).elim
  | [A] => oneA A c.1.1 c.2.2.1 c.2.2.2.1
  | [A,B] => both A B c (cap _ x fit)
  | _ :: _ :: _ :: _ =>
    (no_long c (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))).elim

theorem two_short : Upper 2 3 4 60 (Solo twoK4) :=
  two_upper (fun A a c free ↦ solo_list (bound_twoK4 A a c free))
    (fun _ _ c h ↦ strict_list (pair_d3 c h) (of_decide_eq_true rfl))

theorem two_long (d : ℕ) : Upper 2 d 4 64 Double :=
  two_upper (fun A a c free ↦ strict_list
    ((solo_weight A).trans_le (bound_twoK4 A a c free).1) (of_decide_eq_true rfl))
    (fun _ _ c _ ↦ pair_upper c)

theorem two_full (d r : ℕ) : Upper 2 d r 100 (Solo twoFull) :=
  two_upper (fun A a c _ ↦ solo_list (bound_twoFull A a c))
    (fun _ _ c _ ↦ strict_list (pair_upper c).1 (of_decide_eq_true rfl))


theorem cost_pair3 (c : Template 3 r [A,B]) :
    (A.cost = 1 ∧ B.cost = 2) ∨ (A.cost = 2 ∧ B.cost = 1) :=
  have e : A.cost + B.cost = 3 := c.2.2.1
  have a := c.1.2.1
  have b := c.1.2.2.2.1
  by omega


theorem cost_triple (c : Template 3 r [A,B,C]) :
    A.cost = 1 ∧ B.cost = 1 ∧ C.cost = 1 :=
  have e : A.cost + (B.cost + C.cost) = 3 := c.2.2.1
  have a := c.1.2.1
  have b := c.1.2.2.2.1
  have k := c.1.2.2.2.2.2.1
  by omega


def CostTwo (r b : ℕ) : Prop :=
  ∀ P : Net, P.Atom → P.cost = 2 → P.G.CliqueFree r → tau P.G ≤ b

theorem cost_two_four : CostTwo 4 60 :=
  fun P a e hf ↦ (bound_twoK4 P a e hf).1

theorem cost_two_any (r : ℕ) : CostTwo r 100 :=
  fun P a e _ ↦ (bound_twoFull P a e).1

theorem split_two {b : ℕ} (low : CostTwo r b) (c : Template 3 r [A,B]) :
    weight [A,B] ≤ 8*b :=
  (pair_weight _ _).trans_le ((cost_pair3 c).elim
    (fun ⟨i,j⟩ ↦ Nat.mul_le_mul (bound_one A c.1.1 i).1
      (low B c.1.2.2.1 j c.2.2.2.2.1))
    (fun ⟨i,j⟩ ↦ (Nat.mul_le_mul (low A c.1.1 i c.2.2.2.1)
      (bound_one B c.1.2.2.1 j).1).trans_eq (Nat.mul_comm _ _)))

theorem split_three (c : Template 3 r [A,B,C]) : weight [A,B,C] ≤ 512 :=
  let ⟨i,j,k⟩ := cost_triple c
  (triple_weight _ _ _).trans_le (Nat.mul_le_mul (bound_one A c.1.1 i).1
    (Nat.mul_le_mul (bound_one B c.1.2.2.1 j).1 (bound_one C c.1.2.2.2.2.1 k).1))

theorem three_upper {b : ℕ} (low : CostTwo r b) (less : 8*b < t) (more : 512 < t)
    (single : ∀ P : Net, P.Atom → P.cost = 3 → P.G.CliqueFree r → P.ht ≤ d →
      Limit P t W) :
    Upper 3 d r t (Solo W) :=
  fun L x c fit ↦ match L with
  | [] => (Nat.zero_ne_add_one _ c.2.2.1).elim
  | [A] => solo_list (single A c.1.1 c.2.2.1 c.2.2.2.1
      ((solo_span A).symm.trans_le (cap _ x fit)))
  | [_,_] => strict_list (split_two low c) less
  | [_,_,_] => strict_list (split_three c) more
  | _ :: _ :: _ :: _ :: _ =>
    (no_long c (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))).elim

theorem three_short4 : Upper 3 3 4 576 (Solo shortK4) :=
  three_upper cost_two_four (of_decide_eq_true rfl) (of_decide_eq_true rfl) bound_shortK4

theorem three_long4 (d : ℕ) : Upper 3 d 4 800 (Solo longK4) :=
  three_upper cost_two_four (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (fun A a c hf _ ↦ bound_longK4 A a c hf)

theorem three_short5 : Upper 3 3 5 864 (Solo shortK5) :=
  three_upper (cost_two_any 5) (of_decide_eq_true rfl) (of_decide_eq_true rfl) bound_shortK5

theorem three_long5 (d : ℕ) : Upper 3 d 5 1200 (Solo longK5) :=
  three_upper (cost_two_any 5) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (fun A a c hf _ ↦ bound_longK5 A a c hf)

theorem three_full (d r : ℕ) : Upper 3 d r 1296 (Solo threeFull) :=
  three_upper (cost_two_any r) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (fun A a c _ _ ↦ bound_threeFull A a c)

end Classify
end Count25
