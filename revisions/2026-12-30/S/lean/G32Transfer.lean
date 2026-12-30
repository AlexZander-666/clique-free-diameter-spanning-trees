import G32Pack
open Count25 Count25.Layout Count25.Rule SimpleGraph G32.Cost
namespace G32Address
variable {M L : List Net} {w r d : ℕ} {Y Z : Code w}

theorem transfer (h : Related M L) (c : Template w r L) (l : Labelled M) :
    Template w r M := by
  suffices Clean M ∧ mass M = mass L ∧ Ban r M from
    ⟨this.1,l,this.2.1.trans c.2.2.1,this.2.2⟩
  have clean := c.1
  have ban := c.2.2.2
  clear c l
  induction h with
  | nil => exact ⟨trivial,rfl,trivial⟩
  | cons h _ ih =>
    obtain ⟨a,b,z⟩ := ih clean.2.2 ban.2
    exact ⟨⟨atom_map h.symm clean.1,clean.2.1.trans_eq h.cost.symm,a⟩,
      congrArg₂ Nat.add h.cost b, h.symm.free ban.1,z⟩

theorem layout (h : Related M L) (x : Vec) :
    (build M x).Same (build L x) ∧ span M x = span L x ∧
    (Permit M x ↔ Permit L x) ∧ (∀ q d, Rows M x q d ↔ Rows L x q d) := by
  induction h generalizing x with
  | nil => exact ⟨Net.refl _,rfl,Iff.rfl,fun _ _ => Iff.rfl⟩
  | @cons A B S T h _ ih =>
    obtain ⟨a,b,c,e⟩ := ih (tail x)
    refine ⟨Net.ext_same _ _ (A.join_same _ _ _ h a) _,
      congrArg (x 0 + ·) (congrArg₂ Nat.add h.ht b),?_,?_⟩
    · rw [Permit,Permit,b,c]
      exact and_congr (or_congr ⟨h.closed,h.symm.closed⟩ Iff.rfl) Iff.rfl
    · intro q d
      rw [Rows,Rows,e,h.ht]
      exact and_congr ⟨h.good,h.symm.good⟩ Iff.rfl

theorem same_score (h : Related M L) : weight M = weight L := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ Nat.mul h.trees ih

theorem all_vectors (h : Equivalent Y Z) (d : ℕ) (u : Rule.Lengths w) :
    (Member Y d u ↔ Member Z d u) ∧ (expand Y u).Same (expand Z u) := by
  obtain ⟨a,b,c,e⟩ := layout h.1 (vec u)
  have n := h.1.length_eq
  refine ⟨and_congr ?_ (and_congr (iff_of_eq (congrArg (· = d) b))
    (and_congr c (e 0 d))),a⟩
  constructor
  · intro s
    refine sign_of _ _ _ fun i m => ?_
    rw [← h.2 i m]
    exact sign_get _ _ _ s i (m.trans_eq n.symm)
  · intro s
    refine sign_of _ _ _ fun i m => ?_
    rw [h.2 i (m.trans_eq n)]
    exact sign_get _ _ _ s i (m.trans_eq n)

theorem pool_transfer (h : Equivalent Y Z) (l : Labelled Y.1) (z : Z ∈ pool w d r) :
    Y ∈ pool w d r := by
  obtain ⟨t,u,m⟩ := pool_iff.mp z
  exact pool_iff.mpr ⟨transfer h.1 t l,u,(all_vectors h d u).1.mpr m⟩

def pathAddr (w : ℕ) : Address w := (((0,0),fun _ => 0),fun _ => 1)

def inputs (w : ℕ) : Finset (Address w) :=
  if w = 0 then {pathAddr w} else Finset.univ

theorem path_only (a : Address 0) :
    decode a = if a.2 ⟨0,by decide⟩ = 1 then some ([],fun _ => true) else none := by
  have s : shape a = [] := rfl
  have t : first a = true := rfl
  have e : mark a = fun _ => true := by
    funext i
    have hi : i = 0 := by omega
    subst i; rfl
  rw [decode,s,t,e,read,strip]
  change Option.map _ (Option.map _ (if some (a.2 ⟨0,by decide⟩) = some 1 then _ else none)) = _
  simp only [Option.some.injEq]
  split <;> rfl

theorem cover (hd : 3 ≤ d) (m : Z ∈ pool w d r) :
    ∃ a ∈ inputs w, ∃ Y, decode a = some Y ∧ Y ∈ pool w d r ∧ Equivalent Y Z := by
  obtain ⟨c,u,s,f⟩ := pool_iff.mp m
  have path (e : Z.1 = []) : flags Z.2 0 = true := by
    apply (sign_get _ _ _ s 0 (Nat.zero_le _)).mpr
    have z := f.1
    rw [e,span] at z
    omega
  obtain ⟨a,Y,h,l,t⟩ := encode c (floor_permit _ _ _ s f.2.1) path
  have p := pool_transfer t l m
  by_cases k : w = 0
  · subst w
    refine ⟨pathAddr _,by simp [inputs],Y,?_,p,t⟩
    rw [path_only] at h ⊢
    split at h
    · exact h
    · contradiction
  · exact ⟨a,by simp [inputs,k],Y,h,p,t⟩

end G32Address
