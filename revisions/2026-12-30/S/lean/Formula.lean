import Bridges
namespace Bridge
open SimpleGraph Count25 Count25.Layout Count25.Rule G32
noncomputable section
open scoped Classical
variable (L : List Net) (c : Clean L) (p : Flags) (x : Vec)

def cuts (u v : (K L p).V) :=
  (Finset.range (L.length+1)).filter (fun i => apart L c p i u v)

theorem realDistance (a : Active L p x) (u v : (K L p).V) :
    (build L (plus (floorVec p) x)).G.dist (includeV L c p x u) (includeV L c p x v) =
    (K L p).G.dist u v + ∑ i ∈ cuts L c p u v, x i := by
  refine (distance L c p x u v).trans (congrArg (_ + ·) ?_)
  unfold cuts pay
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  cases e : p i with
  | false => simp [apart_iff,e,a i h e]
  | true => by_cases k : cutSide L c p u i = cutSide L c p v i <;> simp [apart_iff,e,h,k]

def graphFamily (d : ℕ) :=
  Active L p x ∧ Permit L (floorVec p) ∧ (K L p).ht ≤ d ∧
  (∑ i ∈ Finset.range (L.length+1), x i) = d - (K L p).ht ∧
  ∀ u v : (K L p).V, (K L p).G.dist u v - (K L p).ht ≤
    ∑ i ∈ Finset.range (L.length+1) \ cuts L c p u v, x i

theorem family (d : ℕ) : graphFamily L c p x d ↔ Family L c p d x := by
  unfold graphFamily Family VertexPairs
  apply and_congr_right
  intro a
  apply and_congr_right
  intro _
  have row (u v : (K L p).V) :
      (∑ i ∈ Finset.range (L.length+1) \ cuts L c p u v, x i) =
        freeSum (L.length+1) (cutSide L c p u) (cutSide L c p v) x := by
    have z := realDistance L c p x a u v
    have e := distance L c p x u v
    have h := Finset.sum_sdiff (f := x)
      (show cuts L c p u v ⊆ Finset.range (L.length+1) from Finset.filter_subset _ _)
    have s := splitPay (L.length+1) (cutSide L c p u) (cutSide L c p v) x
    unfold K at z
    omega
  simp only [row]
  rw [← and_assoc]
  apply and_congr_left
  intro _
  rw [show (K L p).ht = span L (floorVec p) from build_span ..]
  omega

theorem classification {w d r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r)
    {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = best w d r ↔
    ∃ (Z : Code w) (t : Template w r Z.1) (y : Vec),
      graphFamily Z.1 t.1 (flags Z.2) y d ∧
      tau (K Z.1 (flags Z.2)).G = best w d r ∧
      Nonempty ((build Z.1 (plus (floorVec (flags Z.2)) y)).G ≃g G) := by
  simp only [family]
  exact G32.classification hd hr G
end
end Bridge
