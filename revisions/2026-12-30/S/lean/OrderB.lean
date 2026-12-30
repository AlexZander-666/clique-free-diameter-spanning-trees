import Formula
namespace Bridge
open scoped Classical
open SimpleGraph Count25 Count25.Layout G32

def Ordered {n : ℕ} {F : Vec → Net} (f : Frame n F) :=
  (∀ (a : f.U) i j, i < j → j < n → f.side a j = true → f.side a i = true) ∧
  ∀ j, j < n → f.side f.stop j = true

theorem gapOrdered {n : ℕ} {F : Vec → Net} (f : Frame n F) (o : Ordered f) :
    Ordered f.gap := by
  constructor
  · intro a i j lt hj
    cases a with
    | none => exact fun h => h
    | some u =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact fun _ => rfl
        | succ i => exact o.1 u i j (by omega) (by omega)
  · intro j hj
    cases j with
    | zero => rfl
    | succ j => exact o.2 j (by omega)

theorem ordered (L : List Net) (c : Clean L) : Ordered (chart L c) := by
  induction L with
  | nil => exact gapOrdered base ⟨fun _ _ _ _ h => by omega,fun _ h => by omega⟩
  | cons P L ih =>
    refine gapOrdered ((chart L c.2.2).prepend P c.1.1) ⟨?_,(ih c.2.2).2⟩
    intro u i j lt hj
    cases u with
    | inl => exact fun h => h
    | inr a => exact (ih c.2.2).1 a i j lt hj

variable (L : List Net) (c : Clean L) (p : Flags)

theorem endpoints (i : Mark L p) :
    cutSide L c p (K L p).o i = false ∧ cutSide L c p (K L p).z i = true := by
  let f := chart L c
  have a := sameSide L c p f.start i i.property.1 i.property.2
  have b := sameSide L c p f.stop i i.property.1 i.property.2
  rw [f.root,f.left] at a
  rw [f.last] at b
  exact ⟨a,b.trans ((ordered L c).2 i (Nat.lt_succ_of_le i.property.1))⟩

theorem nested (i j : Mark L p) (lt : i.val < j.val) (v : (K L p).V) :
    cutSide L c p v j = true → cutSide L c p v i = true :=
  (ordered L c).1 (addr L c p v) i j lt (Nat.lt_succ_of_le j.property.1)

theorem edgePay (x : Vec) (a : Active L p x) {u v : (K L p).V}
    (h : (K L p).G.Adj u v) :
    (build L (plus (floorVec p) x)).G.dist (includeV L c p x u) (includeV L c p x v) =
      1 + ∑ i ∈ cuts L c p u v, x i := by
  rw [realDistance L c p x a,dist_eq_one_iff_adj.mpr h]

theorem subdivisions (x : Vec) (a : Active L p x) (i : Mark L p) {u v : (K L p).V}
    (e : s(u,v) = bridge L c p i) :
    (build L (plus (floorVec p) x)).G.dist (includeV L c p x u) (includeV L c p x v) =
      1+x i := by
  have h := (K L p).G.mem_edgeSet.mp (show s(u,v) ∈ (K L p).G.edgeSet by
    rw [e]; exact (spec L c p i).1)
  have eq : cuts L c p u v = {i.val} := by
    ext j
    rw [cuts,Finset.mem_filter,Finset.mem_singleton,apart_iff]
    constructor
    · rintro ⟨_,k,b,n⟩
      exact congrArg Subtype.val (distinct L c p ((((spec L c p ⟨j,k,b⟩).2.2.1 u v h).mp n).symm.trans e))
    · rintro rfl
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le i.property.1),
        i.property.1,i.property.2,((spec L c p i).2.2.1 u v h).mpr e⟩
  rw [edgePay L c p x a h,eq,Finset.sum_singleton]

theorem unchanged (x : Vec) (a : Active L p x) {u v : (K L p).V}
    (h : (K L p).G.Adj u v) (e : ∀ i : Mark L p, s(u,v) ≠ bridge L c p i) :
    (build L (plus (floorVec p) x)).G.Adj (includeV L c p x u) (includeV L c p x v) := by
  have eq : cuts L c p u v = ∅ := by
    ext j
    rw [cuts,Finset.mem_filter,apart_iff]
    exact iff_of_false (fun ⟨_,k,b,n⟩ => e ⟨j,k,b⟩ (((spec L c p ⟨j,k,b⟩).2.2.1 u v h).mp n))
      (Finset.notMem_empty _)
  exact dist_eq_one_iff_adj.mp (by rw [edgePay L c p x a h,eq,Finset.sum_empty,Nat.add_zero])
end Bridge
