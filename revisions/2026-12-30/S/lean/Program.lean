import Costs
import Output
open Count25 Count25.Layout Count25.Rule G32 G32.Hit Finset
namespace G32Algo

variable {E : Type} [DecidableEq E]

/-- Already hit: emit F alone. Otherwise branch over every edge of B. -/
def extendOnce (H : Finset (Finset E)) (B : Finset E) :=
  H.biUnion fun F => if (F ∩ B).Nonempty then {F} else B.image fun e => insert e F

theorem optStep (H : Finset (Finset E)) (B : Finset E) :
    thin (extendOnce H B) = thin (addEdge H B) := by
  have sub : extendOnce H B ⊆ addEdge H B := by
    intro F f
    obtain ⟨A,a,b⟩ := mem_biUnion.mp f
    refine mem_biUnion.mpr ⟨A,a,?_⟩
    split at b
    · rename_i h
      obtain ⟨e,t⟩ := h
      exact mem_image.mpr ⟨e,(mem_inter.mp t).2,
        (insert_eq_of_mem (mem_inter.mp t).1).trans (mem_singleton.mp b).symm⟩
    · exact b
  have dom : ∀ F ∈ addEdge H B, ∃ A ∈ extendOnce H B, A ⊆ F := by
    intro F f
    obtain ⟨A,a,b⟩ := mem_biUnion.mp f
    obtain ⟨e,h,rfl⟩ := mem_image.mp b
    by_cases k : (A ∩ B).Nonempty
    · exact ⟨A,mem_biUnion.mpr ⟨A,a,by rw [if_pos k]; exact mem_singleton_self _⟩,
        subset_insert _ _⟩
    · exact ⟨insert e A,mem_biUnion.mpr ⟨A,a,by rw [if_neg k]; exact mem_image.mpr ⟨e,h,rfl⟩⟩,
        Subset.rfl⟩
  ext F
  simp only [thin,mem_filter]
  constructor
  · rintro ⟨f,m⟩
    refine ⟨sub f,fun G g s => ?_⟩
    obtain ⟨A,a,b⟩ := dom G g
    exact Subset.antisymm s ((m A a (Subset.trans b s)) ▸ b : F ⊆ G)
  · rintro ⟨f,m⟩
    obtain ⟨A,a,b⟩ := dom F f
    exact ⟨m A (sub a) b ▸ a,fun G g => m G (sub g)⟩

def fast : List (Finset E) → Finset (Finset E)
  | [] => {∅}
  | B::L => thin (extendOnce (fast L) B)

theorem fastEq (L : List (Finset E)) : fast L = solve L := by
  induction L with
  | nil => rfl
  | cons B L ih => rw [fast,ih,optStep,solve]

def survivors (L I : List (Finset E)) :=
  (fast L).filter fun F => ∀ S ∈ I, ∃ e ∈ S, e ∉ F

theorem survivorSpec (L I : List (Finset E)) (F : Finset E) :
    F ∈ survivors L I ↔ hits L F ∧ prevOK I F ∧
      ∀ G, G ⊆ F → hits L G → prevOK I G → G = F := by
  rw [survivors,mem_filter,fastEq]
  exact predecessor L I F

theorem localPass (L I : List (Finset E)) (t : Finset E → ℕ) :
    let S := survivors L I
    let s := scorePass t S.toList
    s.count = S.card ∧ (∀ z : ℤ, s.b ≤ z ↔ -1 ≤ z ∧ ∀ F ∈ S, (t F : ℤ) ≤ z) ∧
      (∀ F, F ∈ s.ties ↔ F ∈ S ∧ (t F : ℤ) = s.b) := by
  simpa only [length_toList,mem_toList] using passSpec t (survivors L I).toList

theorem stageBound (L : List (Finset E)) (U B : Finset E)
    (band : ∀ T ∈ L, T ⊆ U) (b : B ⊆ U) :
    (extendOnce (fast L) B).card ≤ 2^U.card := by
  have h : extendOnce (fast L) B ⊆ U.powerset := by
    intro F f
    obtain ⟨A,a,h⟩ := mem_biUnion.mp f
    rw [fastEq] at a
    have z : A ⊆ U := by
      have m := hit_of_mem a
      have p : hits L (A ∩ U) := by
        intro T t
        obtain ⟨e,k,q⟩ := m T t
        exact ⟨e,k,mem_inter.mpr ⟨q,band T t k⟩⟩
      obtain ⟨D,g,u⟩ := (full _ _).mpr p
      have eq := antichain L g a (Subset.trans u inter_subset_left)
      rw [← eq]
      exact Subset.trans u inter_subset_right
    apply mem_powerset.mpr
    split at h
    · exact mem_singleton.mp h ▸ z
    · obtain ⟨e,k,rfl⟩ := mem_image.mp h
      exact insert_subset_iff.mpr ⟨b k,z⟩
  exact (card_le_card h).trans_eq (card_powerset _)

noncomputable section
open scoped Classical
variable {w d r : ℕ} {Z : Code w}

/-- The fixed finite list scanned with the page 11 predicate. -/
def scan (w d r : ℕ) :=
  (codeSpace_finite w).toFinset.filter fun A =>
    Template w r A.1 ∧ Signs A.1 (flags A.2) (vec (Rule.trial A d)) ∧
      Fits A.1 (vec (Rule.trial A d)) d

theorem scanEq (w d r : ℕ) : scan w d r = pool w d r := by
  ext A
  rw [scan,mem_filter,← gate]
  exact and_iff_right_of_imp fun h => (codeSpace_finite w).mem_toFinset.mpr (pool_bound h).1

theorem shortReject (s : d < span Z.1 (floorVec (flags Z.2))) :
    Z ∉ scan w d r := by
  rw [scanEq,gate]
  intro a
  exact Nat.not_le_of_lt s ((floor_le _ _ _ a.2.1).trans_eq a.2.2.1)

theorem firstGate {j : ℕ} (h : Template w r Z.1)
    (f : First Z.1 (flags Z.2) j) (e : span Z.1 (floorVec (flags Z.2)) ≤ d) :
    Z ∈ scan w d r ↔
      Family Z.1 h.1 (flags Z.2) d (spike j (d - span Z.1 (floorVec (flags Z.2)))) := by
  rw [scanEq,gate,and_iff_right h,family_iff,← firstIff h f e,oneTest h]
  rfl

theorem emptyGate (h : Template w r Z.1)
    (n : ∀ i, i ≤ Z.1.length → flags Z.2 i = false) :
    Z ∈ scan w d r ↔ Permit Z.1 (floorVec (flags Z.2)) ∧
      span Z.1 (floorVec (flags Z.2)) = d ∧
      (build Z.1 (floorVec (flags Z.2))).G.diam = d := by
  rw [scanEq,gate,and_iff_right h,← noMarks _ h.1 _ d n,oneTest h]
  rfl

theorem uniform (w d r : ℕ) :
    (answers w d r).card ≤ (scan w d r).card ∧
    (scan w d r).card ≤ (codeSpace_finite w).toFinset.card ∧
    (raw w d r).card ≤ (codeSpace_finite w).toFinset.card * (d+1)^(w+1) := by
  have l : (answers w d r).card ≤ (scan w d r).card := by
    rw [scanEq,answers]; exact card_filter_le _ _
  have b : (scan w d r).card ≤ (codeSpace_finite w).toFinset.card := card_filter_le _ _
  exact ⟨l,b,(rawBound w d r).trans (Nat.mul_le_mul_right _ (l.trans b))⟩
end
end G32Algo

namespace G32Algo
noncomputable section
open Count25 Count25.Layout Count25.Rule G32 Finset
open scoped Classical

/-- Row slots before dropping tautologies or merging equal left sides.
    This concerns the actual answers, not an assumed bound per address. -/
def rowSlots {w : ℕ} (Z : Code w) :=
  let K := build Z.1 (floorVec (flags Z.2))
  (Nat.card K.V).choose 2 +
    ((range (Z.1.length+1)).filter (fun i => flags Z.2 i)).card + 1

theorem descriptionBound (w d r : ℕ) :
    ∑ Z ∈ answers w d r, rowSlots Z ≤
      (codeSpace_finite w).toFinset.card * ((4*w+2).choose 2 + (w+1) + 1) := by
  let R := (4*w+2).choose 2 + (w+1) + 1
  have h : ∀ Z ∈ answers w d r, rowSlots Z ≤ R := by
    intro Z z
    have k := sizes (Z := Z) (pool_iff.mp (mem_filter.mp z).1).1
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.choose_le_choose 2 k.1) k.2.2) 1
  have b := uniform w d r
  calc
    _ ≤ ∑ _Z ∈ answers w d r, R := sum_le_sum h
    _ = (answers w d r).card * R := by simp
    _ ≤ _ := Nat.mul_le_mul_right R (b.1.trans b.2.1)

/-- Every per-code operation on the compressed graph drawn from a fixed
    finite cost table sums to no more than the entire table. -/
theorem chargedScan (w d r : ℕ) (charge : Code w → ℕ) :
    ∑ Z ∈ scan w d r, charge Z ≤ ∑ Z ∈ (codeSpace_finite w).toFinset, charge Z :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem flagPadding {w r d : ℕ} (L : List Net) (a b : Mask w)
    (h : ∀ i, i ≤ L.length → flags a i = flags b i) :
    (∀ u, Member (L,a) d u ↔ Member (L,b) d u) ∧
    ((L,a) ∈ answers w d r ↔ (L,b) ∈ answers w d r) := by
  have m : ∀ u, Member (L,a) d u ↔ Member (L,b) d u := by
    intro u
    apply and_congr _ Iff.rfl
    constructor
    · intro s
      exact sign_of L (flags b) _ fun i k => (h i k) ▸ sign_get L (flags a) _ s i k
    · intro s
      exact sign_of L (flags a) _ fun i k => (h i k).symm ▸ sign_get L (flags b) _ s i k
  refine ⟨m,?_⟩
  rw [answers,mem_filter,mem_filter,pool_iff,pool_iff]
  exact and_congr (and_congr Iff.rfl (exists_congr m)) Iff.rfl
end
end G32Algo
