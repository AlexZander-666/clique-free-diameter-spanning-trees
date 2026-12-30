import Cut
namespace Bridge
open SimpleGraph Count25 Count25.Layout G32
noncomputable section
variable (L : List Net) (c : Clean L) (p : Flags) (i : ℕ)
abbrev K (L : List Net) (p : Flags) := build L (floorVec p)
def eraseBit (p : Flags) (i : ℕ) : Flags := fun j => if j = i then false else p j
def collapse (u : (K L p).V) : (K L (eraseBit p i)).V :=
  (chart L c).atV (floorVec (eraseBit p i)) (addr L c p u)

theorem unerase (onBit : p i = true) :
    plus (floorVec (eraseBit p i)) (spike i 1) = floorVec p := by
  funext j
  by_cases e : j = i <;> simp [plus,spike,floorVec,eraseBit,e,onBit]

theorem contractMetric (hi : i ≤ L.length) (onBit : p i = true) (u v : (chart L c).U) :
    (K L p).G.dist ((chart L c).atV (floorVec p) u) ((chart L c).atV (floorVec p) v) =
    (K L (eraseBit p i)).G.dist ((chart L c).atV (floorVec (eraseBit p i)) u)
      ((chart L c).atV (floorVec (eraseBit p i)) v) +
      if (chart L c).side u i = (chart L c).side v i then 0 else 1 := by
  have h := (chart L c).linear (floorVec (eraseBit p i)) (spike i 1) u v
  rw [unerase p i onBit] at h
  refine h.trans (congrArg (_ + ·) ?_)
  unfold pay
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [spike]
  · intro j _ ne
    simp [spike,ne]

theorem metric (hi : i ≤ L.length) (onBit : p i = true) (x y : (K L p).V) :
    (K L p).G.dist x y =
    (K L (eraseBit p i)).G.dist (collapse L c p i x) (collapse L c p i y) +
    if cutSide L c p x i = cutSide L c p y i then 0 else 1 := by
  have h := contractMetric L c p i hi onBit (addr L c p x) (addr L c p y)
  rw [at_addr,at_addr] at h
  exact h

theorem onto (hi : i ≤ L.length) (onBit : p i = true) :
    Function.Surjective (collapse L c p i) := by
  intro v
  obtain ⟨u,rfl⟩ := compressedCover L c (eraseBit p i) v
  let x := (chart L c).atV (floorVec p) u
  refine ⟨x,(K L (eraseBit p i)).conn.dist_eq_zero_iff.mp ?_⟩
  have h := contractMetric L c p i hi onBit (addr L c p x) u
  rw [at_addr,show x = (chart L c).atV (floorVec p) u from rfl,dist_self] at h
  exact (Nat.eq_zero_of_add_eq_zero_right h.symm)

theorem size (hi : i ≤ L.length) (onBit : p i = true) :
    Nat.card (K L p).V = Nat.card (K L (eraseBit p i)).V + 1 := by
  have h := addSpan L (floorVec (eraseBit p i)) (spike i 1)
  rw [unerase p i onBit] at h
  have pay1 : ∑ j ∈ Finset.range (L.length+1), spike i 1 j = 1 := by
    simp [spike,Finset.mem_range,hi]
  rw [pay1] at h
  unfold K
  rw [Net.size_eq,Net.size_eq,build_mass,build_mass,build_span,build_span,h]
  omega
end
end Bridge
