import G32Bits
open Count25 Count25.Layout Count25.Rule SimpleGraph G32.Cost
namespace G32Address
abbrev Related := List.Forall₂ Net.Same
def Active (p : Flags) (R : Runs) :=
  ∀ i, i ≤ R.length → ((signs (p 0) R)[i]?).getD false = p i

theorem active_cons (p : Flags) (L : List ℕ) {R : Runs} (h : Active (next p) R) :
    Active p ((L,p 1)::R) := by
  intro i m
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.le_of_succ_le_succ m)

theorem pack (L : List Net) (p : Flags) (x : Vec) (clean : Clean L)
    (permit : Permit L x) (sign : Signs L p x) :
    ∃ R : Runs, units R = mass L ∧ R.length = L.length ∧
      (L ≠ [] → Readable R) ∧ Active p R ∧
      ∃ B : Bits, B.length = used (p 0) R ∧ ∃ M,
        read (p 0) R B = some M ∧ Related M L ∧ Labelled M := by
  induction L generalizing p x with
  | nil =>
    refine ⟨[],rfl,rfl,fun m => (m rfl).elim,?_,flagBit (p 0),rfl,[],?_,.nil,
      fun _ m => (List.not_mem_nil m).elim⟩
    · intro i h; have : i = 0 := by simpa using h
      subst i; rfl
    · cases e : p 0 <;> rfl
  | cons P L ih =>
    let _ := Fintype.ofFinite P.V
    obtain ⟨R,u,n,g,a,T,t,M,h,s,l⟩ := ih (next p) (tail x) clean.2.2 permit.2 sign.2
    obtain ⟨B,k,Q,e,q,lab⟩ := piece_exact P clean.1.1
    have finish : P.Closed ∨ p 1 = false ∧ R = [] := by
      rcases permit.1 with c|c
      · exact .inl c
      right
      cases L with
      | nil =>
        have z : tail x 0 = 0 := c
        have m : p 1 = true ↔ 0 < tail x 0 := sign.2
        exact ⟨Bool.eq_false_iff.mpr (fun v => (Nat.ne_of_gt (m.mp v)) z),
          List.length_eq_zero_iff.mp n⟩
      | cons A L =>
        have pos := clean.2.2.1.2.1
        rw [span] at c
        omega
    have v := widths_valid clean.1 clean.2.1 finish
    have back : R = [] ∨ Readable R := by
      by_cases d : L = []
      · exact .inl (List.length_eq_zero_iff.mp (n.trans (by rw [d]; rfl)))
      · exact .inr (g d)
    refine ⟨(widths P,p 1)::R,?_,congrArg Nat.succ n,
      fun _ => prepend v back,active_cons p _ a,flagBit (p 0) ++ (B ++ T),?_,
      Q::M,read_step _ _ _ _ _ _ k e h,.cons q s,cons_label lab l⟩
    · exact congrArg₂ Nat.add (widths_sum clean.1.1) u
    · rw [used,List.length_append,List.length_append,k,t]; rfl

theorem pad {n : ℕ} (B : Bits) (h : B.length ≤ n) :
    ∃ f : Fin n → Fin 2, List.ofFn f = B ++ List.replicate (n-B.length) 0 := by
  let T := B ++ List.replicate (n-B.length) 0
  have eq : T.length = n := by simp [T,Nat.add_sub_of_le h]
  change ∃ f : Fin n → Fin 2, List.ofFn f = T
  rw [← eq]
  exact ⟨T.get,List.ofFn_get T⟩

def Equivalent {w : ℕ} (Y Z : Code w) :=
  Related Y.1 Z.1 ∧ ∀ i, i ≤ Z.1.length → flags Y.2 i = flags Z.2 i

/-- Input is the original template with structurally permitted support.
    No distance rows, winner condition, or encoding witness are assumed. -/
theorem encode {w r : ℕ} {Z : Code w} (c : Template w r Z.1)
    (permit : Permit Z.1 (floorVec (flags Z.2))) (path : Z.1 = [] → flags Z.2 0 = true) :
    ∃ a : Address w, ∃ Y, decode a = some Y ∧ Labelled Y.1 ∧ Equivalent Y Z := by
  let p := flags Z.2
  obtain ⟨R,u,n,g,a,B,k,M,h,s,l⟩ := pack Z.1 p _ c.1 permit (floor_sign _ _)
  have uu := u.trans c.2.2.1
  have surj (f : Fin (edgeCap w) → Fin 2) :
      ∃ A : Address w, shape A = R ∧ first A = p 0 ∧ A.2 = f := by
    by_cases d : Z.1 = []
    · have e : R = [] := List.length_eq_zero_iff.mp (n.trans (by rw [d]; rfl))
      have z : w = 0 := uu.symm.trans (by rw [e]; rfl)
      exact ⟨(((0,0),fun _ => 0),f),by simp [shape,z,e],
        by rw [first,if_pos z]; exact (path d).symm,rfl⟩
    · exact shape_surj uu (g d) _ f
  obtain ⟨A,ar,af,_⟩ := surj (fun _ => 0)
  have size := used_cap A
  rw [ar,af,← k] at size
  obtain ⟨f,ef⟩ := pad B size
  obtain ⟨D,dr,df,de⟩ := surj f
  refine ⟨D,(M,mark D),?_,l,s,?_⟩
  · rw [decode,df,dr,de,ef,read_padding _ _ _ _ k.ge,h]; rfl
  · intro i hi
    have lt := Nat.lt_succ_of_le (hi.trans (Rule.len c))
    change flags (mark D) i = p i
    rw [flags,dif_pos lt,mark,dr,df]
    exact a i (hi.trans_eq n.symm)
end G32Address
