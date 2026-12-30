import Blocks
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {d r : ℕ} {P Q : Net}
theorem pathIso (x : Vec) (e : x 0 = d) :
    Nonempty ((build [] x).G ≃g (pathBand d).G) :=
  whole (terminal x ((Nat.zero_add _).trans e) (fun _ _ _ => rfl))

theorem path (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Matches 0 d r 1 (fun _ : Unit => True) (fun _ => pathBand d) := by
  apply transfer (zero hd hr)
  · rintro L x (e : L = []) b
    subst L
    exact ⟨(),trivial,pathIso x (by simpa [Budget] using b)⟩
  · intro _ _
    exact ⟨[],push d nilVec,rfl,by simp [Budget,push],pathIso _ rfl⟩

theorem twoIso (x : Vec) (p : one P) (q : one Q)
    (e : 4+(x 0+x 1+x 2) = d) (y : Ends d) (a : y.a = x 0+1) (c : y.c = x 2+1) :
    Nonempty ((build [P,Q] x).G ≃g (y.pairs false false).G) := by
  let B := y.pairs false false
  let s := x 0+2
  let t := s+x 1
  have look (u : ℕ) (hu : u = x 0 ∨ u = t) : Looks B u tA := by
    refine ⟨by unfold t s at hu; omega,?_⟩
    intro i hi
    unfold t s at hu
    simp [B,Ends.pairs,Ends.thick,tA]
    split_ifs <;> omega
  have left := oneA p (look _ (.inl rfl))
  have right := oneA q (look _ (.inr rfl))
  have flat (i : ℕ) (hi : i ≠ y.a ∧ i ≠ d-y.c) : B.extra i = 0 := by
    simp [B,Ends.pairs,Ends.thick,hi]
  have front : Flat B 0 (x 0) := fun i _ _ => flat i (by omega)
  have mid : Flat B s t := fun i _ _ => flat i (by dsimp [t,s] at *; omega)
  have last : Flat B (t+2) d := fun i _ _ => flat i (by dsimp [t,s] at *; omega)
  have endEq : t+2+x 2 = d := by dsimp [t,s]; omega
  have tailP := terminal (tail (tail x)) (s := t+2) endEq last
  have next : Nonempty (Part B (build [Q] (tail x)) s d) :=
    extend (x 1) (join right tailP (last _ le_rfl (by omega))) mid
  have all := join left next (mid _ le_rfl (Nat.le_add_right _ _))
  rw [← Nat.zero_add (x 0)] at all front
  exact whole (extend (x 0) all front)

theorem double (hd : 4 ≤ d) :
    Matches 2 d 4 64 (fun y : Ends d => y.a+y.c ≤ d-2) (fun y => y.pairs false false) := by
  apply transfer (second_4_long hd)
  · rintro _ x ⟨P,Q,rfl,p,q⟩ b
    have e := (money2 P Q x).mp b
    let y : Ends d := ⟨x 0+1,x 2+1,by omega,by omega,by omega⟩
    exact ⟨y,by dsimp [y]; omega,twoIso x p q e y rfl rfl⟩
  · intro y hy
    obtain ⟨P,p⟩ := exists_one
    have ha := y.left
    have hc := y.right
    let x := push (y.a-1) (push (d-2-(y.a+y.c)) (push (y.c-1) nilVec))
    have e : 4+(x 0+x 1+x 2) = d := by
      change 4+(y.a-1+(d-2-(y.a+y.c))+(y.c-1)) = d
      omega
    exact ⟨[P,P],x,⟨P,P,rfl,p,p⟩,(money2 P P x).mpr e,
      twoIso x p p e y (Nat.sub_add_cancel ha).symm (Nat.sub_add_cancel hc).symm⟩
end Bridge
