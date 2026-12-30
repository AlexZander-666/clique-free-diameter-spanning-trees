import LinkMarks
open G32 Count25 Count25.Layout SimpleGraph
namespace Link32
noncomputable section

def level {n : ℕ} {F : Vec → Net} (f : Frame n F) (x : Vec) (u : f.U) :=
  (F x).G.dist (F x).o (f.atV x u)
variable {n : ℕ} {F : Vec → Net}

theorem here (f : Frame n F) (x : Vec) (h : x 0 = 1) (u : f.gap.U) :
    f.gap.side u 0 = true ↔ 0 < level f.gap x u := by
  change Option f.U at u
  cases u with
  | none =>
    change false = true ↔ 0 < ((F (tail x)).extend (x 0)).G.dist _ _
    exact iff_of_false Bool.false_ne_true (by change ¬0 < level f.gap x none; rw [show level f.gap x none = 0 from dist_self]; omega)
  | some a =>
    have t : level f.gap x (some a) = x 0 + level f (tail x) a := depth _ _ _
    rw [t,h]
    exact iff_of_true rfl (by omega)

theorem side_at (M : List Net) (c : Clean M) (p : Flags) (i : ℕ) (b : i ≤ M.length)
    (h : p i = true) (u : (chart M c).U) :
    (chart M c).side u i = true ↔ place M p i < level (chart M c) (floorVec p) u := by
  induction M generalizing i p with
  | nil =>
    have : i = 0 := by simpa using b
    subst i
    exact here base (floorVec p) (by simp [floorVec,h]) u
  | cons P M ih =>
    let f := chart M c.2.2
    let g := f.prepend P c.1.1
    let y := floorVec (Layout.next p)
    let k := floorVec p 0
    cases i with
    | zero => exact here g (floorVec p) (by simp [floorVec,h]) u
    | succ i =>
      rw [place]
      change g.gap.side u (i+1) = true ↔ k + P.ht + place M (Layout.next p) i <
        level g.gap (floorVec p) u
      change Option (P.V ⊕ f.U) at u
      cases u with
      | none =>
        have z : level g.gap (floorVec p) none = 0 := dist_self
        erw [z]
        exact iff_of_false Bool.false_ne_true (Nat.not_lt_zero _)
      | some a =>
        have z : level g.gap (floorVec p) (some a) = k + level g y a := depth _ _ _
        erw [z]
        cases a with
        | inl x =>
          have e : level g y (Sum.inl x) = P.G.dist P.o x :=
            (P.glue _).dist_left P.conn (build M y).conn _ _
          erw [e]
          have t := c.1.1 x
          exact iff_of_false Bool.false_ne_true (by omega)
        | inr x =>
          have e : level g y (Sum.inr x) = P.ht + level f y x :=
            (P.glue _).dist_cross P.conn (build M y).conn _ _
          erw [e,Nat.add_assoc k P.ht,Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left]
          exact ih c.2.2 (Layout.next p) i (Nat.le_of_succ_le_succ b) h x

theorem side_level (M : List Net) (c : Clean M) (p : Flags) (i : ℕ) (b : i ≤ M.length)
    (h : p i = true) (u : (build M (floorVec p)).V) :
    cutSide M c p u i = true ↔ place M p i <
      (build M (floorVec p)).G.dist (build M (floorVec p)).o u := by
  have t := side_at M c p i b h (addr M c p u)
  unfold level at t
  rw [at_addr] at t
  exact t
end
end Link32
