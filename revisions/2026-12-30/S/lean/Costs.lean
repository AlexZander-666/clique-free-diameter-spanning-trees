import Cost
import Hit
import Gate

open Count25 Count25.Layout Count25.Rule G32
namespace G32Algo
variable {α : Type*} [DecidableEq α]

structure Summary (α : Type*) where
  b : ℤ
  count : ℕ
  ties : Finset α

def scorePass (t : α → ℕ) : List α → Summary α
  | [] => ⟨-1,0,∅⟩
  | a::l =>
    let s := scorePass t l
    ⟨max (t a : ℤ) s.b, s.count+1,
      if (t a : ℤ) > s.b then {a}
      else if (t a : ℤ) = s.b then insert a s.ties else s.ties⟩

theorem passSpec (t : α → ℕ) (L : List α) :
    (scorePass t L).count = L.length ∧
    (∀ z : ℤ, (scorePass t L).b ≤ z ↔ -1 ≤ z ∧ ∀ a ∈ L, (t a : ℤ) ≤ z) ∧
    (∀ a, a ∈ (scorePass t L).ties ↔ a ∈ L ∧ (t a : ℤ) = (scorePass t L).b) := by
  induction L with
  | nil => simp [scorePass]
  | cons x l ih =>
    obtain ⟨n,b,e⟩ := ih
    have le : ∀ a ∈ l, (t a : ℤ) ≤ (scorePass t l).b := ((b _).mp le_rfl).2
    refine ⟨by simp [scorePass,n],?_,?_⟩
    · intro z
      simp only [scorePass,max_le_iff,b,List.forall_mem_cons]
      tauto
    · intro a
      simp only [scorePass,List.mem_cons]
      have h := le a
      split
      · rw [Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inl rfl,by omega⟩
        · rintro ⟨ha|ha,_⟩
          · exact ha
          · have := h ha; omega
      · split
        · rw [Finset.mem_insert,e]
          by_cases f : a = x
          · subst a; simp; omega
          · simp only [f,false_or]; rw [max_eq_right (by omega)]
        · rw [e,max_eq_right (by omega)]
          by_cases f : a = x
          · subst a; simp; omega
          · simp only [f,false_or]

theorem attainedPass (t : α → ℕ) (L : List α) (ne : L ≠ []) :
    (scorePass t L).ties.Nonempty := by
  induction L with
  | nil => contradiction
  | cons x l ih =>
    simp only [scorePass]
    split
    · exact Finset.singleton_nonempty _
    · split
      · exact Finset.insert_nonempty _ _
      · apply ih
        intro e
        subst l
        simp only [scorePass] at *
        omega

open scoped Classical in
theorem globalPass (w d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    let t := fun Z : Code w => weight Z.1
    let s := scorePass t (pool w d r).toList
    s.b = best w d r ∧ s.count = (pool w d r).card ∧ s.ties = answers w d r := by
  let t := fun Z : Code w => weight Z.1
  let s := scorePass t (pool w d r).toList
  obtain ⟨n,b,e⟩ := passSpec t (pool w d r).toList
  have eq : s.b = best w d r := by
    apply le_antisymm
    · refine (b _).mpr ⟨by omega,fun a m => ?_⟩
      exact Int.ofNat_le.mpr (Finset.le_sup (f := t) (Finset.mem_toList.mp m))
    · obtain ⟨Z,m⟩ := has_answer w hd hr
      obtain ⟨p,v⟩ := Finset.mem_filter.mp m
      have h := ((b s.b).mp le_rfl).2 Z (Finset.mem_toList.mpr p)
      change (weight Z.1 : ℤ) ≤ s.b at h
      rwa [v] at h
  refine ⟨eq,n.trans (Finset.length_toList _),?_⟩
  ext a
  rw [e,Finset.mem_toList,answers,Finset.mem_filter]
  change (_ ∧ (weight a.1 : ℤ) = s.b) ↔ _
  rw [eq,Int.ofNat_inj]

/-- Counts before tests. One new unit either lengthens the last part
    or starts a part after one of three possible gaps. -/
def shapeCount : ℕ → ℕ
  | 0 => 6
  | n+1 => shapeCount n + 3 * shapeCount n

theorem shapeFormula (n : ℕ) : shapeCount n = 6 * 4^n := by
  induction n with
  | zero => rfl
  | succ n h => rw [shapeCount,h,pow_succ]; omega

theorem sizes {w r : ℕ} {Z : Code w} (h : Template w r Z.1) :
    let K := build Z.1 (floorVec (flags Z.2))
    Nat.card K.V ≤ 4*w+2 ∧ K.ht ≤ 3*w+1 ∧
      ((Finset.range (Z.1.length+1)).filter (fun i => flags Z.2 i)).card ≤ w+1 := by
  let K := build Z.1 (floorVec (flags Z.2))
  have a : Nat.card K.V ≤ 4*w+2 := compressed _ _ h
  have s := K.size_eq
  have k : K.cost = w := (build_mass _ _).trans h.2.2.1
  refine ⟨a,by change K.ht ≤ _; omega,?_⟩
  exact (Finset.card_filter_le _ _).trans ((Finset.card_range _).trans_le
    (Nat.succ_le_succ (len h)))

/-- Aggregate budget for a direct scan charging unit arithmetic and comparisons.
    The per-address envelope is explicit and separate from the sum identity. -/
def unitBudget (N p : ℕ) := 2^N * N^2 + N^3 + (N.choose 2+p+1)*(p+1)

theorem totalBudget (w : ℕ) (A : Finset (Cost.Address w)) :
    ∑ _ ∈ A, unitBudget (4*w+2) (w+1) ≤
    shapeCount (w-1) * 2^Cost.edgeCap w * unitBudget (4*w+2) (w+1) := by
  rw [shapeFormula]
  exact Cost.work _ _ _ _ (fun _ _ => le_rfl)
end G32Algo
