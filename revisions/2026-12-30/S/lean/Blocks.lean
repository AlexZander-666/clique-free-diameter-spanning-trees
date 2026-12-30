import Transfer
import LocalB
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {d r w t h : ℕ} {P : Net} {m : Bool} {T : Tile h}

def Straight (T : Tile h) (m : Bool) :=
  ∀ i ≤ h, T.width i = (if 1 ≤ i ∧ i < h then 1 else 0) ∧
    (T.dropAt i = true ↔ 1 ≤ i ∧ i < h ∧ m = true ∧ 2*i = h)

theorem blockIso (x : Vec) (e : h+(x 0+x 1) = d) (p : Piece P T)
    (b : Straight T m) (sz : 2 ≤ h) (y : Ends d) (a : y.a = x 0+1) (c : y.c = x 1+1) :
    Nonempty ((build [P] x).G ≃g (y.pairs true m).G) := by
  have look : Looks (y.pairs true m) (x 0) T := by
    refine ⟨by omega,?_⟩
    intro i hi
    rw [(b i hi).1,(b i hi).2]
    simp only [Ends.pairs,Ends.thick]
    cases m <;> simp <;> split_ifs <;> omega
  apply solo x (p look) (by omega)
  · intro i _ hi
    simp only [Ends.pairs,Ends.thick]
    split <;> omega
  · intro i lo hi
    simp only [Ends.pairs,Ends.thick]
    split <;> omega

theorem straightTransfer {W : Net → Prop}
    (z : Solution w d r h t (Solo W)) (ne : ∃ P, W P)
    (shape : ∀ {P}, W P → Piece P T) (b : Straight T m) (sz : 2 ≤ h) (hd : h ≤ d) :
    Matches w d r t (fun y : Ends d => y.a+y.c = d-(h-2)) (fun y => y.pairs true m) := by
  apply singleTransfer z
  · intro P x p e
    let y : Ends d := ⟨x 0+1,x 1+1,by omega,by omega,by omega⟩
    exact ⟨y,by dsimp [y]; omega,blockIso x e (shape p) b sz y rfl rfl⟩
  · intro y hy
    obtain ⟨P,p⟩ := ne
    have ha := y.left
    have hc := y.right
    let x := lengths y.a y.c
    have e : h+(x 0+x 1) = d := by change h+(y.a-1+(y.c-1)) = d; omega
    exact ⟨P,x,p,e,blockIso x e (shape p) b sz y (Nat.sub_add_cancel ha).symm
      (Nat.sub_add_cancel hc).symm⟩

theorem blockA (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Matches 1 d r 8 (fun y : Ends d => y.a+y.c = d) (fun y => y.pairs true false) :=
  straightTransfer (first hd hr) exists_one oneA
    (by intro i hi; simp [tA]; split_ifs <;> omega) (by decide) (by omega)

theorem blockAA (hd : 3 ≤ d) (hr : 5 ≤ r) :
    Matches 2 d r 100 (fun y : Ends d => y.a+y.c = d-1) (fun y => y.pairs true false) :=
  straightTransfer (second_free hd hr) exists_twoFull twoAA
    (by intro i hi; simp [tAA]; split_ifs <;> omega) (by decide) hd

theorem straight3 (m : Bool) : Straight (tAAA m) m := by
  intro i hi
  cases m <;> simp [tAAA] <;> split_ifs <;> omega

theorem k4long (hd : 4 ≤ d) :
    Matches 3 d 4 800 (fun y : Ends d => y.a+y.c = d-2) (fun y => y.pairs true true) :=
  straightTransfer (third_4_long hd) exists_longK4 longA4 (straight3 true) (by decide) hd

theorem k5long (hd : 4 ≤ d) :
    Matches 3 d 5 1200 (fun y : Ends d => y.a+y.c = d-2) (fun y => y.pairs true false) :=
  straightTransfer (third_5_long hd) exists_longK5 longA5 (straight3 false) (by decide) hd

theorem shortIso (x : Vec) (e : 3+(x 0+x 1) = 3) (p : twoK4 P) :
    ∃ b, Nonempty ((build [P] x).G ≃g (shortPair b).G) := by
  obtain ⟨b,k⟩ := shortAA p
  have look : Looks (shortPair b) (x 0) (tAA b (!b)) := by
    refine ⟨by omega,?_⟩
    intro i hi
    cases b <;> simp [shortPair,tAA] <;> split_ifs <;> omega
  exact ⟨b,solo x (k look) (by omega)
    (by intro i _ hi; simp [shortPair]; omega) (by intro i lo hi; simp [shortPair]; omega)⟩

theorem blockShort : Matches 2 3 4 60 (fun _ : Bool => True) shortPair := by
  apply singleTransfer second_4_3
  · intro P x p e
    obtain ⟨b,g⟩ := shortIso x e p
    exact ⟨b,trivial,g⟩
  · intro b _
    obtain ⟨P,p⟩ := exists_twoK4
    obtain ⟨a,⟨g⟩⟩ := shortIso nilVec rfl p
    obtain ⟨⟨⟩,⟨i⟩⟩ := shortPairClass.2.2.1 a trivial
    obtain ⟨⟨⟩,⟨j⟩⟩ := shortPairClass.2.2.1 b trivial
    exact ⟨P,nilVec,p,rfl,⟨(g.trans i).trans j.symm⟩⟩
end Bridge
