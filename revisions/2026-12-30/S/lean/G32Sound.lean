import G32Scan
open Count25 Count25.Layout Count25.Rule Count25.Classify G32.Cost
namespace G32Address
def Proper : Runs → Prop
  | [] => True
  | (L,b)::R => Valid L b R ∧ Proper R

theorem valid_change {a c : ℕ} {L : List ℕ} {b : Bool} {R : Runs}
    (v : Valid (a::L) b R) : Valid ((c+1)::L) b R := by
  refine ⟨by simp,?_,?_⟩
  · rintro (_|i) h
    · simp at h
    · exact v.2.1 (i+1) h
  · have h := v.2.2
    cases L with
    | nil =>
      simp at h
      rcases h with z|z
      · have := v.1; simp [z] at this
      · exact Or.inr z
    | cons => exact h

theorem valid_start {L : List ℕ} {b : Bool} {R : Runs}
    (v : Valid L b R) : Valid (1::L) b R := by
  refine ⟨by simp,?_,?_⟩
  · rintro (_|i) h
    · simp at h
    · exact congrArg Nat.succ (v.2.1 i h)
  · cases L with
    | nil => have := v.1; simp at this
    | cons => exact v.2.2

theorem proper_parse (t : Fin 3) (s : List (Fin 4)) : Proper (parse t s) := by
  induction s with
  | nil =>
    by_cases u : t = 0 <;> simp [parse,start,u,Proper,Valid]
    all_goals
      rintro (_|_|i) m
      · contradiction
      · first | rfl | contradiction
      · simp at m
  | cons c s ih =>
    change Proper (step c (parse t s))
    obtain ⟨a,L,b,R,h⟩ := (parsed t s).1
    rw [h] at ih ⊢
    rw [step]
    split
    · exact ⟨valid_change ih.1,ih.2⟩
    split
    · exact ⟨valid_start ih.1,ih.2⟩
    refine ⟨⟨by decide,?_,.inl rfl⟩,ih⟩
    rintro (_|_|i) m
    · contradiction
    · rfl
    · simp at m

theorem shape_proper {w : ℕ} (a : Address w) : Proper (shape a) := by
  unfold shape
  split
  · trivial
  · exact proper_parse _ _

theorem upper_level (k : ℕ) (L : List ℕ) {x : Point} (m : x ∈ tailPts k L) :
    x.1 < k + L.length := by
  induction L generalizing k with
  | nil => contradiction
  | cons b L ih =>
    rw [List.length_cons]
    rcases List.mem_append.mp m with a|a
    · have := (row_mem.mp a).1; omega
    · have := ih _ a; omega

theorem size_below (k : ℕ) (L : List ℕ) (i : ℕ) (lt : i < k) : sizeAt k L i = 0 := by
  induction L generalizing k with
  | nil => rfl
  | cons b L ih => rw [sizeAt,if_neg (by omega),ih _ (by omega),Nat.zero_add]

theorem size_get (k : ℕ) (L : List ℕ) (i : ℕ) (m : i < L.length) :
    sizeAt k L (k+i) = L[i]+1 := by
  induction L generalizing k i with
  | nil => contradiction
  | cons b L ih =>
    cases i with
    | zero => rw [sizeAt,Nat.add_zero,if_pos rfl,size_below _ _ _ (by omega),Nat.add_zero]; rfl
    | succ i =>
      rw [sizeAt,if_neg (by omega),Nat.zero_add,show k+i.succ = k+1+i by omega,
        ih _ _ (Nat.lt_of_succ_lt_succ m)]; rfl

theorem piece_sound {L : List ℕ} {B : Bits} {P : Net} {b : Bool} {R : Runs}
    (v : Valid L b R) (e : piece L B = some P) :
    P.Atom ∧ P.cost = L.sum ∧ P.V = Fin (Nat.card P.V) ∧
      (P.Closed ∨ b = false ∧ R = []) := by
  unfold piece at e
  split at e
  case isFalse => contradiction
  rename_i h
  obtain rfl := Option.some.inj e
  let Q : Net := { V := Ix L, G := graph L B, o := 0, z := last L, conn := h.connected }
  change Q.Atom ∧ Q.cost = L.sum ∧ Q.V = Fin (Nat.card Q.V) ∧
    (Q.Closed ∨ b = false ∧ R = [])
  let _ : Fintype Q.V := inferInstanceAs (Fintype (Ix L))
  have level : Q.G.dist Q.o = lev L := funext h.dist
  have ht : Q.ht = L.length := (h.dist _).trans (end_level L)
  have root : Q.Rooted := by
    intro x
    rw [level,ht]
    have u : xy L x ∈ pts L := (pts L).get_mem x
    unfold lev
    rcases List.mem_cons.mp u with m|m
    · rw [m]; exact Nat.zero_le _
    · have := upper_level _ _ m; omega
  have wid (i : ℕ) (m : i < L.length) : num Q (1+i) = L[i]+1 := by
    unfold num
    rw [level]
    refine (counted (pts L) _).trans ?_
    simp only [pts,List.countP_cons,count_tail,decide_eq_true_eq]
    rw [if_neg (by omega),Nat.add_zero,size_get _ _ _ m]
  have pos : 0 < L.length := List.length_pos_iff.mpr (fun z => by
    have := v.1; rw [z] at this; contradiction)
  have back : widths Q = L := by
    apply List.ext_getElem (by rw [widths_len,ht])
    intro i m n
    have u := collect_get (num Q) 1 Q.ht i (n.trans_eq ht.symm)
    rw [wid i n] at u
    exact Option.some.inj ((List.getElem?_eq_getElem m).symm.trans u)
  refine ⟨⟨root,ht.symm ▸ pos,?_⟩,(widths_sum root).symm.trans (congrArg List.sum back),
    congrArg Fin (Nat.card_fin _).symm,?_⟩
  · intro j a l s
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    have m : i < L.length := by omega
    have u : num Q i.succ = 1 := (Q.single_iff _).mp s
    rw [show i.succ = 1+i by omega,wid _ m] at u
    have z := v.2.1 i ((List.getElem?_eq_getElem m).trans (by simp; omega))
    omega
  · rcases v.2.2 with a|a
    · have m : L.length-1 < L.length := by omega
      rw [List.getElem?_eq_getElem m,Option.some.injEq] at a
      have z := wid _ m
      rw [show 1+(L.length-1) = Q.ht by omega,a] at z
      obtain ⟨x,_,u⟩ := (Q.single_iff _).mpr z
      exact Or.inl fun y m => (u y m).trans (u Q.z rfl).symm
    · exact Or.inr a
end G32Address
