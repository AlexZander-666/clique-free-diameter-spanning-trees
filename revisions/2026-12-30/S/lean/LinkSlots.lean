import LinkSide
open Count25 Count25.Layout G32 Steps32
namespace Link32
noncomputable section
variable {M : List Net} {p : Flags} {A : List ℕ}
structure Slots (M : List Net) (p : Flags) (A : List ℕ) where
  f : Fin A.length → ℕ
  inj : Function.Injective f
  onBit : ∀ k, f k ≤ M.length ∧ p (f k) = true
  onto : ∀ i, i ≤ M.length → p i = true → ∃ k, f k = i
  depth : ∀ k, marks A k = place M p (f k)

def numbering (M : List Net) (p : Flags) (A : List ℕ)
    (h : A = (ids (M.length+1) p).map (place M p)) : Slots M p A := by
  subst A
  let I := ids (M.length+1) p
  let e := finCongr (List.length_map (as := I) (place M p))
  refine ⟨I.get ∘ e,?_,?_,?_,?_⟩
  · exact (fun _ _ x => e.injective ((id_nd _ _).get_inj_iff.mp x))
  · intro k
    obtain ⟨a,b⟩ := (id_mem _ _ _).mp (I.get_mem (e k))
    exact ⟨Nat.le_of_lt_succ a,b⟩
  · intro i hi t
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((id_mem _ _ _).mpr ⟨Nat.lt_succ_of_le hi,t⟩)
    exact ⟨e.symm j,congrArg I.get (e.apply_symm_apply j)⟩
  · intro k
    simp only [marks,List.get_eq_getElem,List.getElem_map]
    rfl

theorem sum_slots (s : Slots M p A) (v : Vec) (a : Active M p v) :
    (∑ k, v (s.f k)) = ∑ i ∈ Finset.range (M.length+1), v i := by
  let T := (Finset.range (M.length+1)).filter fun i => p i = true
  have m (i : ℕ) : i ∈ T ↔ i ≤ M.length ∧ p i = true := by simp [T]
  have e : (∑ k, v (s.f k)) = ∑ i ∈ T, v i := by
    apply Finset.sum_bij (fun k _ => s.f k)
    · exact fun k _ => (m _).mpr (s.onBit k)
    · exact fun _ _ _ _ t => s.inj t
    · intro i hi
      obtain ⟨k,rfl⟩ := s.onto _ ((m i).mp hi).1 ((m i).mp hi).2
      exact ⟨k,Finset.mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  rw [e]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro i hi u
  have b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply a i b
  cases h : p i with
  | false => rfl
  | true => exact (u ((m _).mpr ⟨b,h⟩)).elim

theorem lift_slots (s : Slots M p A) (x : Fin A.length → ℕ) :
    ∃ v, Active M p v ∧ x = v ∘ s.f := by
  classical
  let v (i : ℕ) := if h : ∃ k, s.f k = i then x h.choose else 0
  refine ⟨v,?_,?_⟩
  · intro i _ b
    unfold v
    split
    next h =>
      obtain ⟨k,rfl⟩ := h
      exact (Bool.false_ne_true (b.symm.trans (s.onBit k).2)).elim
    rfl
  · funext k
    change x k = v (s.f k)
    have h : ∃ j, s.f j = s.f k := ⟨k,rfl⟩
    unfold v; rw [dif_pos h,s.inj h.choose_spec]

abbrev compressed (M : List Net) (p : Flags) := build M (floorVec p)

theorem slot_sum (s : Slots M p A) (c : Clean M) (v : Vec) (a : Active M p v)
    {n : ℕ} (l : Trees32.V n → ℕ) (i j : Trees32.V n) (u z : (compressed M p).V)
    (hu : (compressed M p).G.dist (compressed M p).o u = l i)
    (hz : (compressed M p).G.dist (compressed M p).o z = l j) :
    contribution l (marks A) (v ∘ s.f) i j =
      freeSum (M.length+1) (cutSide M c p u) (cutSide M c p z) v := by
  let t (k : ℕ) := if cutSide M c p u k = cutSide M c p z k then v k else 0
  have activeT : Active M p t := by intro k b h; simp [t,a k b h]
  refine Eq.trans ?_ (sum_slots s t activeT)
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨b,h⟩ := s.onBit k
  have f := side_level M c p _ b h u
  have g := side_level M c p _ b h z
  rw [hu] at f
  rw [hz] at g
  have eq : (Steps32.same (l i) (l j) (marks A k) = true) ↔ cutSide M c p u (s.f k) = cutSide M c p z (s.f k) := by
    rw [Steps32.same,decide_eq_true_eq,s.depth]
    rw [Bool.eq_iff_iff,f,g]; omega
  simp only [eq,t,Function.comp_apply]
end
end Link32
