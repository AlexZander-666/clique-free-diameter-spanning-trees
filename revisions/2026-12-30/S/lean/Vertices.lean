import Equality

namespace G32
open Count25 Count25.Layout Count25.Rule
noncomputable section

/-- Duplicate addresses can occur at a shared cut vertex. Any two names for
    the same vertex agree on every *marked* side. No equality of unmarked
    bits is required. -/
theorem consistent {n : ℕ} {F : Vec → Net} (f : Frame n F) (b : Vec) (u v : f.U)
    (e : f.atV b u = f.atV b v) (i : ℕ) (hi : i < n) (pos : 0 < b i) :
    f.side u i = f.side v i := by
  have h := f.linear nilVec b u v
  have p : plus nilVec b = b := funext fun j => Nat.zero_add (b j)
  rw [p,e,SimpleGraph.dist_self] at h
  by_contra ne
  have a : b i ≤ pay n (f.side u) (f.side v) b :=
    (if_neg ne : (if f.side u i = f.side v i then 0 else b i) = b i).symm.trans_le
      (Finset.single_le_sum
        (f := fun j => if f.side u j = f.side v j then 0 else b j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
  omega

variable (L : List Net) (c : Clean L) (p : Flags)

def addr (v : (build L (floorVec p)).V) : (chart L c).U :=
  Classical.choose (compressedCover L c p v)

theorem at_addr (v : (build L (floorVec p)).V) :
    (chart L c).atV (floorVec p) (addr L c p v) = v :=
  Classical.choose_spec (compressedCover L c p v)

def cutSide (v : (build L (floorVec p)).V) : Flags :=
  (chart L c).side (addr L c p v)

def includeV (x : Vec) (v : (build L (floorVec p)).V) :
    (build L (plus (floorVec p) x)).V :=
  (chart L c).atV (plus (floorVec p) x) (addr L c p v)

theorem distance (x : Vec) (u v : (build L (floorVec p)).V) :
    (build L (plus (floorVec p) x)).G.dist (includeV L c p x u) (includeV L c p x v) =
    (build L (floorVec p)).G.dist u v + pay (L.length+1) (cutSide L c p u) (cutSide L c p v) x := by
  have e := (chart L c).linear (floorVec p) x (addr L c p u) (addr L c p v)
  rw [at_addr,at_addr] at e
  exact e

theorem injective (x : Vec) : Function.Injective (includeV L c p x) := by
  intro u v e
  have h := distance L c p x u v
  rw [e,SimpleGraph.dist_self] at h
  exact (build L (floorVec p)).conn.dist_eq_zero_iff.mp (by omega)

theorem sameSide (u : (chart L c).U) (i : ℕ) (hi : i ≤ L.length) (pos : p i = true) :
    cutSide L c p ((chart L c).atV (floorVec p) u) i = (chart L c).side u i :=
  consistent (chart L c) _ _ u (at_addr _ _ _ _) i (Nat.lt_succ_of_le hi)
    (by simp [floorVec,pos])

def VertexPairs (x : Vec) :=
  ∀ u v : (build L (floorVec p)).V,
    (build L (floorVec p)).G.dist u v - (build L (floorVec p)).ht ≤
    freeSum (L.length+1) (cutSide L c p u) (cutSide L c p v) x

theorem vertex_iff (x : Vec) (h : Active L p x) :
    VertexPairs L c p x ↔ Pairs (chart L c) (floorVec p) x := by
  constructor
  · intro a u v
    have z := a ((chart L c).atV (floorVec p) u) ((chart L c).atV (floorVec p) v)
    apply z.trans_eq
    apply Finset.sum_congr rfl
    intro i hi
    have b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    cases t : p i with
    | false => simp [h i b t]
    | true => rw [sameSide L c p u i b t,sameSide L c p v i b t]
  · intro a u v
    have z := a (addr L c p u) (addr L c p v)
    rw [at_addr,at_addr] at z
    exact z

def Family (d : ℕ) (x : Vec) :=
  Active L p x ∧ Permit L (floorVec p) ∧
  span L (floorVec p) + ∑ i ∈ Finset.range (L.length+1), x i = d ∧ VertexPairs L c p x

theorem family_iff (d : ℕ) (x : Vec) : Family L c p d x ↔ X L c p d x :=
  ⟨fun ⟨a,b,t,h⟩ => ⟨a,b,t,(vertex_iff L c p x a).mp h⟩,
   fun ⟨a,b,t,h⟩ => ⟨a,b,t,(vertex_iff L c p x a).mpr h⟩⟩

open SimpleGraph in
theorem classification {w d r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r)
    {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = best w d r ↔
    ∃ (Z : Code w) (t : Template w r Z.1) (x : Vec),
      Family Z.1 t.1 (flags Z.2) d x ∧
      tau (build Z.1 (floorVec (flags Z.2))).G = best w d r ∧
      Nonempty ((build Z.1 (plus (floorVec (flags Z.2)) x)).G ≃g G) := by
  simp only [family_iff]
  exact allTies hd hr G

end
end G32
