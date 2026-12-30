import Transfer
import LocalB
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {d r : ℕ} {P : Net} {rev u v : Bool}

def orient (x : Vec) (e : 3+(x 0+x 1) = d) (rev : Bool) : Ends d :=
  if rev then ⟨x 1+1,x 0+1,by omega,by omega,by omega⟩
  else ⟨x 0+1,x 1+1,by omega,by omega,by omega⟩

set_option maxHeartbeats 1000000 in
theorem mixedIso (x : Vec) (e : 3+(x 0+x 1) = d) (p : Piece P (tMix rev u v)) :
    Nonempty ((build [P] x).G ≃g ((orient x e rev).mixed u v).G) := by
  let B := (orient x e rev).mixed u v
  have look : Looks (B.order rev) (x 0) (tMix rev u v) := by
    refine ⟨by omega,?_⟩
    intro i hi
    cases rev <;> simp [B,Band.order,Band.reverse,orient,Ends.mixed,tMix] <;>
      split_ifs <;> first | omega | (cases u <;> cases v <;> simp <;> omega)
  have l : Flat (B.order rev) 0 (x 0) := by
    intro i _ hi
    cases rev <;> simp [B,Band.order,Band.reverse,orient,Ends.mixed] <;> split_ifs <;> omega
  have rr : Flat (B.order rev) (x 0+3) d := by
    intro i lo hi
    cases rev <;> simp [B,Band.order,Band.reverse,orient,Ends.mixed] <;> split_ifs <;> omega
  obtain ⟨iso⟩ := solo x (p look) (by omega) l rr
  exact ⟨iso.trans (B.orientIso rev)⟩

theorem tiny (x : Vec) (e : 3+(x 0+x 1) = 3) (rev : Bool) :
    orient x e rev = short := by
  apply Ends.ext <;> cases rev <;> simp [orient,short] <;> omega

theorem k4small : Matches 3 3 4 576 (fun _ : Unit => True)
    (fun _ => short.mixed true true) := by
  apply singleTransfer third_4_3
  · intro P x p e
    obtain ⟨b,k⟩ := mix4 p
    exact ⟨(),trivial,by rw [← tiny x e b]; exact mixedIso x e k⟩
  · intro _ _
    obtain ⟨P,p⟩ := exists_shortK4
    obtain ⟨b,k⟩ := mix4 p
    exact ⟨P,nilVec,p,rfl,by rw [← tiny nilVec rfl b]; exact mixedIso (d := 3) nilVec rfl k⟩

theorem k5small : Matches 3 3 5 864 (fun _ : Bool => True)
    (fun b => short.mixed b (!b)) := by
  apply singleTransfer third_5_3
  · intro P x p e
    obtain ⟨rev,b,k⟩ := mix5 p
    exact ⟨b,trivial,by rw [← tiny x e rev]; exact mixedIso x e k⟩
  · intro b _
    obtain ⟨P,p,k⟩ := both5 b
    exact ⟨P,nilVec,p,rfl,by rw [← tiny nilVec rfl false]; exact mixedIso (d := 3) nilVec rfl k⟩

theorem freeMix (hd : 3 ≤ d) (hr : 6 ≤ r) :
    Matches 3 d r 1296 (fun x : Ends d => x.a+x.c = d-1)
      (fun x => x.mixed false false) := by
  apply singleTransfer (third_free hd hr)
  · intro P x p e
    obtain ⟨b,k⟩ := mix6 p
    exact ⟨orient x e b,by cases b <;> simp [orient] <;> omega,mixedIso x e k⟩
  · intro y hy
    obtain ⟨P,k,_⟩ := cert_1231_6_g254
    have p : threeFull P := .inl ⟨_,List.mem_singleton.mpr rfl,k⟩
    have ha := y.left
    have hc := y.right
    let x := lengths y.a y.c
    have e : 3+(x 0+x 1) = d := by change 3+(y.a-1+(y.c-1)) = d; omega
    have eq : orient x e false = y :=
      Ends.ext _ _ (Nat.sub_add_cancel ha) (Nat.sub_add_cancel hc)
    exact ⟨P,x,p,e,by rw [← eq]; exact mixedIso x e (byMap map254 k)⟩
end Bridge
