import Marks
namespace Bridge
open SimpleGraph Count25 Count25.Layout G32
noncomputable section
variable (L : List Net) (c : Clean L) (p : Flags)
abbrev Mark (L : List Net) (p : Flags) := {i : ℕ // i ≤ L.length ∧ p i = true}

theorem crossing (i : Mark L p) (x y : (K L p).V) (a : (K L p).G.Adj x y) :
    cutSide L c p x i ≠ cutSide L c p y i ↔ collapse L c p i x = collapse L c p i y := by
  have h := metric L c p i i.property.1 i.property.2 x y
  rw [dist_eq_one_iff_adj.mpr a] at h
  rw [← (K L (eraseBit p i)).conn.dist_eq_zero_iff]
  by_cases e : cutSide L c p x i = cutSide L c p y i
  · rw [if_pos e] at h
    exact iff_of_false (fun n => n e) (by omega)
  · rw [if_neg e] at h
    exact iff_of_true e (by omega)

def Marked (i : Mark L p) (e : Sym2 (K L p).V) :=
  e ∈ (K L p).G.edgeSet ∧ (K L p).G.IsBridge e ∧
  (∀ x y, (K L p).G.Adj x y →
    (cutSide L c p x i ≠ cutSide L c p y i ↔ s(x,y) = e)) ∧
  ∀ x y, ((K L p).G.deleteEdges {e}).Reachable x y ↔ cutSide L c p x i = cutSide L c p y i

theorem mark (i : Mark L p) : ∃! e, Marked L c p i e := by
  obtain ⟨a,b,n,h,k⟩ := collision _ (onto L c p i i.property.1 i.property.2)
    (size L p i i.property.1 i.property.2)
  have dist := metric L c p i i.property.1 i.property.2 a b
  rw [h,dist_self] at dist
  have ne : cutSide L c p a i ≠ cutSide L c p b i := fun eq =>
    n ((K L p).conn.dist_eq_zero_iff.mp (by rw [dist,if_pos eq]))
  have adj : (K L p).G.Adj a b := dist_eq_one_iff_adj.mp (by rw [dist,if_neg ne])
  have onlyE (x y) (m : (K L p).G.Adj x y) (q : cutSide L c p x i ≠ cutSide L c p y i) :
      s(x,y) = s(a,b) := k x y m.ne ((crossing L c p i x y m).mp q)
  have split := splitCut (K L p).conn (fun x => cutSide L c p x i) a b ne onlyE
  refine ⟨s(a,b),⟨adj,isBridge_iff.mpr (fun t => ne ((split a b).mp t)),?_,split⟩,?_⟩
  · intro x y m
    refine ⟨onlyE x y m,?_⟩
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ne
    · exact Ne.symm ne
  · intro e g
    exact ((g.2.2.1 a b adj).mp ne).symm

def bridge (i : Mark L p) := Classical.choose (mark L c p i).exists

theorem spec (i : Mark L p) : Marked L c p i (bridge L c p i) :=
  Classical.choose_spec (mark L c p i).exists

theorem separate (i j : Mark L p) {x y : (K L p).V}
    (a : (K L p).G.Adj x y) (e : s(x,y) = bridge L c p i) (n : j.val ≠ i.val) :
    cutSide L c p x j = cutSide L c p y j :=
  have same := (crossing L c p i x y a).mp (((spec L c p i).2.2.1 x y a).mpr e)
  consistent (chart L c) (floorVec (eraseBit p i)) (addr L c p x) (addr L c p y)
    same j (Nat.lt_succ_of_le j.property.1) (by simp [floorVec,eraseBit,n,j.property.2])

theorem distinct : Function.Injective (bridge L c p) := by
  intro i j e
  obtain ⟨x,y,h⟩ : ∃ x y, s(x,y) = bridge L c p i := by
    cases bridge L c p i with | h a b => exact ⟨a,b,rfl⟩
  have a : (K L p).G.Adj x y := (K L p).G.mem_edgeSet.mp (by rw [h]; exact (spec L c p i).1)
  exact Subtype.ext (by_contra fun n => ((spec L c p j).2.2.1 x y a).mpr
    (h.trans e) (separate L c p i j a h (Ne.symm n)))

def apart (i : ℕ) (x y : (K L p).V) :=
  ∃ m : Mark L p, m.val = i ∧ ¬ ((K L p).G.deleteEdges {bridge L c p m}).Reachable x y

theorem apart_iff (i : ℕ) (x y : (K L p).V) :
    apart L c p i x y ↔ i ≤ L.length ∧ p i = true ∧ cutSide L c p x i ≠ cutSide L c p y i := by
  constructor
  · rintro ⟨m,rfl,h⟩
    exact ⟨m.property.1,m.property.2,fun e => h (((spec L c p m).2.2.2 x y).mpr e)⟩
  · rintro ⟨b,t,n⟩
    let m : Mark L p := ⟨i,b,t⟩
    exact ⟨m,rfl,fun h => n (((spec L c p m).2.2.2 x y).mp h)⟩
end
end Bridge
