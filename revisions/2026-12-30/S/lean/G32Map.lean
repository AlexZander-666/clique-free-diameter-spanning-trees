import G32Sound
open Count25 Count25.Layout Count25.Rule G32.Cost
namespace G32Address
variable {w r : ℕ} {Y Z : Code w}

theorem read_sound {R : Runs} {b : Bool} {B : Bits} {M : List Net}
    (p : Proper R) (h : read b R B = some M) :
    Clean M ∧ Labelled M ∧ mass M = units R ∧ M.length = R.length ∧
      ∀ x : Vec, (∀ i, i ≤ R.length →
        (0 < x i ↔ ((signs b R)[i]?).getD false = true)) → Permit M x := by
  induction R generalizing M b B with
  | nil =>
    rw [read] at h
    cases a : strip b B <;> rw [a] at h
    · contradiction
    obtain rfl := Option.some.inj h
    exact ⟨trivial,fun _ m => (List.not_mem_nil m).elim,rfl,rfl,fun _ _ => trivial⟩
  | cons q R ih =>
    rcases q with ⟨L,c⟩
    rw [read] at h
    split at h
    case h_1 => contradiction
    rename_i T _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨P,m,S,s,rfl⟩ := h
    obtain ⟨a,k,l,f⟩ := piece_sound p.1 m
    obtain ⟨u,v,g,n,d⟩ := ih p.2 s
    refine ⟨⟨a,p.1.1.trans_eq k.symm,u⟩,cons_label l v,congrArg₂ Nat.add k g,
      congrArg Nat.succ n,?_⟩
    intro x z
    refine ⟨?_,d (tail x) (fun i m => z (i+1) (Nat.succ_le_succ m))⟩
    rcases f with e|⟨rfl,rfl⟩
    · exact .inl e
    have zz : 0 < x 1 ↔ false = true := z 1 le_rfl
    have e := List.length_eq_zero_iff.mp n
    subst S
    exact .inr (Nat.eq_zero_of_not_pos (fun t => Bool.false_ne_true (zz.mp t)))

def Structural (Y : Code w) : Prop :=
  Clean Y.1 ∧ Labelled Y.1 ∧ mass Y.1 = w ∧ Permit Y.1 (floorVec (flags Y.2)) ∧
    (Y.1 = [] → flags Y.2 0 = true)

theorem decode_sound {a : Address w} (h : decode a = some Y) :
    Structural Y ∧ Y.1.length = (shape a).length ∧
      ∀ i : Fin (w+1), Y.1.length < i.val → Y.2 i = false := by
  unfold decode at h
  obtain ⟨M,m,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c,l,u,n,v⟩ := read_sound (shape_proper a) m
  have massEq := u.trans (shape_units a)
  refine ⟨⟨c,l,massEq,v _ ?_,?_⟩,n,fun i hi => unused_false a i (n.symm.trans_lt hi)⟩
  · intro i hi
    have k := Nat.lt_succ_of_le ((hi.trans_eq n.symm).trans ((length_le M c).trans_eq massEq))
    change 0 < floorVec (flags (mark a)) i ↔ _
    rw [floorVec,flags,dif_pos k]
    change (0 < if mark a ⟨i,k⟩ then 1 else 0) ↔ mark a ⟨i,k⟩ = true
    cases mark a ⟨i,k⟩ <;> decide
  · intro e
    have z : w = 0 := massEq.symm.trans (by rw [show M = [] from e]; rfl)
    change flags (mark a) 0 = true
    rw [flags,dif_pos (Nat.succ_pos _),mark,first,if_pos z]
    rfl

def Kept (r : ℕ) (Y : Code w) := Structural Y ∧ Ban r Y.1

theorem compressed_free (hr : 4 ≤ r) (Y : Code w) :
    (build Y.1 (floorVec (flags Y.2))).G.CliqueFree r ↔ Ban r Y.1 :=
  build_ban (by omega) _ _

theorem kept_cover (m : Kept r Z) :
    ∃ a ∈ inputs w, ∃ Y, decode a = some Y ∧ Kept r Y ∧ Equivalent Y Z ∧
      weight Y.1 = weight Z.1 ∧
      ∀ d u, (Member Y d u ↔ Member Z d u) ∧ (expand Y u).Same (expand Z u) := by
  obtain ⟨⟨c,l,k,p,f⟩,b⟩ := m
  have t : Template w r Z.1 := ⟨c,l,k,b⟩
  obtain ⟨a,Y,h,g,u⟩ := encode t p f
  have q : ∃ A ∈ inputs w, decode A = some Y := by
    by_cases z : w = 0
    · subst w
      refine ⟨pathAddr _,by simp [inputs],?_⟩
      rw [path_only] at h ⊢
      split at h
      · exact h
      · contradiction
    · exact ⟨a,by simp [inputs,z],h⟩
  obtain ⟨A,d,e⟩ := q
  exact ⟨A,d,Y,e,⟨(decode_sound e).1,(transfer u.1 t g).2.2.2⟩,u,same_score u.1,
    all_vectors u⟩
end G32Address
