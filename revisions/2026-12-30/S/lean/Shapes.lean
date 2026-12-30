import Bands

namespace Orb
open Band
variable {d : ℕ}

/-- a and c count outer singleton runs, including their endpoints. -/
structure Ends (d : ℕ) where
  a : ℕ
  c : ℕ
  left : 0 < a
  right : 0 < c
  room : a+c ≤ d

namespace Ends
variable (x y : Ends d)

def flip : Ends d := ⟨x.c,x.a,x.right,x.left,(Nat.add_comm ..).trans_le x.room⟩

theorem ext (h : x.a = y.a) (k : x.c = y.c) : x = y := by
  cases x; cases y; congr

def Covers (P : Band d) :=
  0 < P.extra x.a ∧ 0 < P.extra (d-x.c) ∧
  ∀ i ≤ d, 0 < P.extra i → x.a ≤ i ∧ i ≤ d-x.c

theorem outer {P Q : Band d} (px : x.Covers P) (qy : y.Covers Q)
    (m : P.Match Q false) : x = y :=
  have ux : x.a ≤ d := by have := x.room; omega
  have uy : y.a ≤ d := by have := y.room; omega
  have l := qy.2.2 _ ux (px.1.trans_eq (m _ ux).1)
  have r := qy.2.2 _ (Nat.sub_le d x.c) (px.2.1.trans_eq (m _ (Nat.sub_le d x.c)).1)
  have l' := px.2.2 _ uy (qy.1.trans_eq (m _ uy).1.symm)
  have r' := px.2.2 _ (Nat.sub_le d y.c) (qy.2.1.trans_eq (m _ (Nat.sub_le d y.c)).1.symm)
  x.ext y (le_antisymm l'.1 l.1)
    (by have := x.room; have := y.room; omega)

theorem outerRev {P Q : Band d} (px : x.Covers P) (qy : y.Covers Q)
    (m : P.Match Q true) : x.flip = y :=
  have ux : x.a ≤ d := by have := x.room; omega
  have uy : y.a ≤ d := by have := y.room; omega
  have rwx := P.mirror Q m
  have l := qy.2.2 _ (bounded true ux) (px.1.trans_eq (m _ ux).1)
  have r := qy.2.2 _ (bounded true (Nat.sub_le d x.c)) (px.2.1.trans_eq (m _ (Nat.sub_le d x.c)).1)
  have l' := px.2.2 _ (bounded true uy) (qy.1.trans_eq (rwx _ uy).1)
  have r' := px.2.2 _ (bounded true (Nat.sub_le d y.c)) (qy.2.1.trans_eq (rwx _ (Nat.sub_le d y.c)).1)
  by
    have := x.room
    have := y.room
    simp only [turn,if_true] at l r l' r'
    exact x.flip.ext y (show x.c = y.a by omega) (show x.a = y.c by omega)

/-- fill=false gives isolated fat levels, fill=true gives a block.
    middle=true removes the internal edge halfway along the block. -/
def thick (fill : Bool) (i : ℕ) :=
  i = x.a ∨ i = d-x.c ∨ (fill = true ∧ x.a ≤ i ∧ i ≤ d-x.c)

instance (fill : Bool) (i : ℕ) : Decidable (x.thick fill i) := by
  unfold thick
  infer_instance

def pairs (fill middle : Bool) : Band d where
  extra i := if x.thick fill i then 1 else 0
  cut i := x.thick fill i ∧ middle = true ∧ 2*i = x.a+(d-x.c)
  left := by
    have := x.room; have := x.left
    exact if_neg (by unfold thick; omega)
  right := by
    have := x.room; have := x.right
    exact if_neg (by unfold thick; omega)
  room _ h := by rw [if_pos h.1]; exact Nat.zero_lt_one

theorem coversPairs (f m : Bool) : x.Covers (x.pairs f m) :=
  ⟨by simp [pairs,thick],by simp [pairs,thick],fun i _ h => by
    have := x.room
    have a : x.thick f i := of_not_not (fun n => by simp [pairs,n] at h)
    unfold thick at a; omega⟩

theorem reflected (f m : Bool) : (x.pairs f m).Match (x.flip.pairs f m) true :=
  fun i hi =>
    have := x.room
    have e : x.thick f i ↔ x.flip.thick f (turn true d i) := by
      cases f <;> simp [thick,flip,turn] <;> omega
    by
      simp only [pairs,← e]
      exact ⟨trivial,and_congr_right fun _ => and_congr_right fun _ => by
        simp only [flip,turn,if_true]; omega⟩

theorem pairsIso (hd : 3 ≤ d) (f m : Bool) :
    Nonempty ((x.pairs f m).G ≃g (y.pairs f m).G) ↔ x = y ∨ x.flip = y :=
  ((x.pairs f m).iso (y.pairs f m) hd).trans
    ⟨Or.imp (x.outer y (x.coversPairs f m) (y.coversPairs f m))
      (x.outerRev y (x.coversPairs f m) (y.coversPairs f m)),
      Or.rec (fun e => Or.inl (e ▸ (show (x.pairs f m).Match (x.pairs f m) false from
        fun _ _ => ⟨rfl,Iff.rfl⟩))) (fun e => Or.inr (e ▸ x.reflected f m))⟩

/-- Orient the pair before the triple. The flags describe the missing
    internal edges, including both possible locations when r=5. -/
def mixed (u v : Bool) : Band d where
  extra i := if i = x.a then 1 else if i = d-x.c then 2 else 0
  cut i := (i = x.a ∧ u = true) ∨ (i = d-x.c ∧ v = true)
  left := by have := x.left; have := x.room; split_ifs <;> omega
  right := by have := x.right; have := x.room; split_ifs <;> omega
  room i h := by split_ifs <;> omega

theorem coversMixed (u v : Bool) : x.Covers (x.mixed u v) :=
  ⟨by simp [mixed],by simp [mixed]; split <;> omega, fun i _ h => by
    have := x.room
    simp only [mixed] at h
    split_ifs at h <;> omega⟩

theorem mixedIso (hd : 3 ≤ d) (sep : x.a+x.c < d) (u v s t : Bool) :
    Nonempty ((x.mixed u v).G ≃g (y.mixed s t).G) ↔ x = y ∧ u = s ∧ v = t := by
  rw [Band.iso _ _ hd]
  constructor
  · rintro (h|h)
    · have e := x.outer y (x.coversMixed u v) (y.coversMixed s t) h
      subst y
      have l := (h x.a (by omega)).2
      have r := (h (d-x.c) (Nat.sub_le ..)).2
      have ne : x.a ≠ d-x.c := by omega
      simp [mixed,turn,ne,Ne.symm ne] at l r
      exact ⟨rfl,l,r⟩
    · have e := x.outerRev y (x.coversMixed u v) (y.coversMixed s t) h
      subst y
      have w := (h x.a (by omega)).1
      have ne : d-x.a ≠ x.c := by omega
      simp [mixed,turn,flip,ne] at w
  · rintro ⟨rfl,rfl,rfl⟩
    exact Or.inl fun _ _ => ⟨rfl,Iff.rfl⟩

end Ends
end Orb
