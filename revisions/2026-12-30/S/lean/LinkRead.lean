import LinkPiece
open G32Address G32.Cost Count25 Count25.Layout Count25.Rule
namespace Link32
noncomputable section
def signal (b : Bool) (R : Runs) : Flags := fun i => ((signs b R)[i]?).getD false
def paint (b : Bool) (R : Runs) (B : Bits) :=
  (read b R B).map fun M => build M (floorVec (signal b R))

theorem front (R : Runs) (B : Bits) :
    flat true R = 0::flat false R ∧
    paint true R (0::B) = none ∧
    paint true R (1::B) = (paint false R B).map (fun P => P.extend 1) := by
  cases R with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p R =>
    rcases p with ⟨L,c⟩
    refine ⟨rfl,rfl,?_⟩
    simp only [paint,G32Address.read,strip,if_true,Bool.false_eq_true,if_false,List.head?_cons,List.tail_cons,
      Option.bind_eq_bind,Option.pure_def]
    cases piece L (B.take (edges 0 0 L).length) <;>
      cases read c R (B.drop (edges 0 0 L).length) <;> rfl

theorem paint_cons (L : List ℕ) (c : Bool) (R : Runs) (B C : Bits)
    (n : (edges 0 0 L).length = B.length) :
    paint false ((L,c)::R) (B++C) = attach (piece L B) (paint c R C) := by
  simp only [paint,G32Address.read,strip,if_false,Bool.false_eq_true,n,List.take_left,
    List.drop_left,Option.bind_eq_bind,Option.pure_def]
  cases piece L B <;> cases read c R C <;> rfl

theorem paste_end {L : List ℕ} {c : Bool} {R : Runs} {B C : Bits}
    (h : Valid L c R) (n : (edges 0 0 L).length = B.length)
    (t : agree (piece (flat c R) C) (paint c R C)) :
    agree (piece (L++flat c R) (B++C)) (attach (piece L B) (paint c R C)) := by
  rcases h.2.2 with u|⟨rfl,rfl⟩
  · have a : Ends L := by
      cases L with
      | nil => rfl
      | cons x L =>
        have eq : (x::L).getLast (by simp) = 0 :=
          (List.getLast_eq_getElem _).trans (Option.some.inj
            ((List.getElem?_eq_getElem (by simp : (x::L).length-1 < (x::L).length)).symm.trans u))
        exact eq
    apply paste a n _ t
    cases piece L B <;> first | exact True.intro | exact Net.refl _
  · change agree (piece (L++[]) (B++C)) (attach (piece L B) (some Net.point))
    have e : piece L (B++C) = piece L B := by
      have eq : G32Address.graph L (B++C) = G32Address.graph L B := by
        have m : (edges 0 0 L).zip (B++C) = (edges 0 0 L).zip B := by
          simpa using (List.zip_append (r₁ := []) (r₂ := C) n)
        ext i j
        change i ≠ j ∧ (hit _ _ _ _ ∨ hit _ _ _ _) ↔ i ≠ j ∧ (hit _ _ _ _ ∨ hit _ _ _ _)
        simp only [hit,m]
      unfold piece
      simp only [eq]
    rw [List.append_nil,e]
    cases piece L B with
    | none => trivial
    | some P => exact (Net.join_pt P).symm

theorem read_all (R : Runs) (p : Proper R) (b : Bool) (B : Bits)
    (m : used b R ≤ B.length) :
    agree (piece (flat b R) B) (paint b R B) := by
  induction R generalizing b B with
  | nil =>
    cases b with
    | false => exact point_ok B
    | true =>
      cases B with
      | nil => contradiction
      | cons d T =>
        rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
        · rw [(front [] T).2.1,(front [] T).1,prefix_bad]; trivial
        · rw [(front [] T).2.2,(front [] T).1]; exact prefix_ok (point_ok T)
  | cons q R ih =>
    rcases q with ⟨L,c⟩
    have base (D : Bits) (n : (edges 0 0 L).length + used c R ≤ D.length) :
        agree (piece (flat false ((L,c)::R)) D) (paint false ((L,c)::R) D) := by
      let k := (edges 0 0 L).length
      have len : k = (D.take k).length := by rw [List.length_take,min_eq_left (by unfold k; omega)]
      have a := ih p.2 c (D.drop k) (by rw [List.length_drop]; unfold k; omega)
      have e := paste_end p.1 len a
      rw [← paint_cons L c R _ _ len,List.take_append_drop] at e
      exact e
    cases b with
    | false =>
      apply base
      simpa [used,flagBit] using m
    | true =>
      cases B with
      | nil => simp [used,flagBit] at m
      | cons d T =>
        rw [(front _ T).1]
        rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
        · rw [(front _ T).2.1,prefix_bad]; trivial
        · rw [(front _ T).2.2]
          apply prefix_ok
          apply base
          simp only [used,flagBit,if_true,List.length_cons,List.length_nil] at m
          omega

theorem decode_join {w : ℕ} (a : Address w) :
    agree (piece (tailOf a) (List.ofFn a.2))
      ((decode a).map fun Y => build Y.1 (floorVec (flags Y.2))) := by
  have t := read_all _ (shape_proper a) (first a) (List.ofFn a.2)
    (by rw [List.length_ofFn]; exact used_cap a)
  have e : flags (mark a) = signal (first a) (shape a) := by
    funext i
    rw [flags]
    split
    · rfl
    next u =>
      unfold signal
      rw [List.getElem?_eq_none (by simp only [signs,List.length_cons,List.length_map]; have := limits a; omega)]
      rfl
  unfold paint at t
  simp only [decode,Option.map_map,Function.comp_def,e]
  exact t
end
end Link32
