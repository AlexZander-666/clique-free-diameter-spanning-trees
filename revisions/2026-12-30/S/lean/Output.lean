import Gate

open Count25 Count25.Layout Count25.Rule SimpleGraph
namespace G32Algo
noncomputable section
open scoped Classical
variable {w r d : ℕ} {Z : Code w}

abbrev Box (w d : ℕ) := Fin (w+1) → Fin (d+1)
def unpack (a : Box w d) : Rule.Lengths w := fun i => (a i).val

/-- An active coordinate is bounded. Padding can be arbitrarily large,
    so normalization must precede a finite search for graph representatives. -/
theorem normalize {u : Rule.Lengths w} (m : Member Z d u) :
    ∃ a : Box w d, Member Z d (unpack a) ∧ expand Z (unpack a) = expand Z u := by
  let a : Box w d := fun i => ⟨min (u i) d,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h : ∀ i, i ≤ Z.1.length → vec (unpack a) i = vec u i := by
    intro i hi
    have t := m.2.1
    rw [span_sum] at t
    have b : vec u i ≤ ∑ j ∈ Finset.range (Z.1.length+1), vec u j :=
      Finset.single_le_sum (f := vec u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have l : vec u i ≤ d := by omega
    unfold vec at l ⊢
    split
    · rename_i e
      rw [dif_pos e] at l
      exact min_eq_left l
    · rfl
  have q := activeSlots (Z := Z) (d := d) h
  exact ⟨a,q.1.mpr m,q.2⟩

def raw (w d r : ℕ) : Finset Net :=
  (((answers w d r) ×ˢ (Finset.univ : Finset (Box w d))).filter
    (fun p => Member p.1 d (unpack p.2))).image (fun p => expand p.1 (unpack p.2))

theorem rawSpec (P : Net) : P ∈ raw w d r ↔
    ∃ Z ∈ answers w d r, ∃ u, Member Z d u ∧ expand Z u = P := by
  constructor
  · intro h
    obtain ⟨⟨Z,a⟩,m,e⟩ := Finset.mem_image.mp h
    have k := Finset.mem_filter.mp m
    exact ⟨Z,(Finset.mem_product.mp k.1).1,_,k.2,e⟩
  · rintro ⟨Z,h,u,m,rfl⟩
    obtain ⟨a,n,e⟩ := normalize m
    exact Finset.mem_image.mpr ⟨(Z,a),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,n⟩,e⟩

def Covers (L : List Net) {V : Type} (G : SimpleGraph V) :=
  ∃ P ∈ L, Nonempty (P.G ≃g G)

def keep : List Net → List Net
  | [] => []
  | P::T => let R := keep T; if Covers R P.G then R else P::R

theorem coverage (L : List Net) {V : Type} (G : SimpleGraph V) :
    Covers (keep L) G ↔ Covers L G := by
  induction L with
  | nil => rfl
  | cons P T ih =>
    have cons (A : List Net) : Covers (P::A) G ↔ Nonempty (P.G ≃g G) ∨ Covers A G := by
      simp only [Covers,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [keep,cons,← ih]
    split
    · rename_i h
      refine ⟨Or.inr,?_⟩
      intro hab
      rcases hab with ha|a
      · obtain ⟨e⟩ := ha
        obtain ⟨Q,m,⟨f⟩⟩ := h
        exact ⟨Q,m,⟨f.trans e⟩⟩
      · exact a
    · exact cons _

theorem uniqueReps (L : List Net) :
    (keep L).Pairwise (fun P Q => ¬ Nonempty (P.G ≃g Q.G)) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons P T ih =>
    rw [keep]
    split
    · exact ih
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_,ih⟩
      rintro Q m ⟨e⟩
      exact h ⟨Q,m,⟨e.symm⟩⟩

def reps (w d r : ℕ) := keep (raw w d r).toList

theorem exactReps (hd : 3 ≤ d) (hr : 4 ≤ r) {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = best w d r ↔ Covers (reps w d r) G := by
  rw [Rule.exact hd hr G,reps,coverage]
  constructor
  · rintro ⟨Z,h,u,m,f⟩
    exact ⟨_,Finset.mem_toList.mpr ((rawSpec _).mpr ⟨Z,h,u,m,rfl⟩),f⟩
  · rintro ⟨P,p,f⟩
    obtain ⟨Z,h,u,m,rfl⟩ := (rawSpec _).mp (Finset.mem_toList.mp p)
    exact ⟨Z,h,u,m,f⟩

theorem noRepeat (w d r : ℕ) :
    (reps w d r).Pairwise (fun P Q => ¬ Nonempty (P.G ≃g Q.G)) := uniqueReps _

theorem rawBound (w d r : ℕ) :
    (raw w d r).card ≤ (answers w d r).card * (d+1)^(w+1) := by
  unfold raw
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq ?_)
  simp [Box]
end
end G32Algo
