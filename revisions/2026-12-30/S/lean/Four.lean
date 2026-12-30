import Match
import Mathlib.Data.Finset.Card

namespace Orb.Matching
open Finset

inductive V where
 | l
 | a (i : A)
 | b (i : B)
 | r
deriving DecidableEq

open V

def As : Finset V := univ.image a
def Bs : Finset V := univ.image b
def core := As ∪ Bs
def left := insert l As
def right := insert r Bs

@[simp] theorem aIn (x : A) : a x ∈ As := mem_image.mpr ⟨x,mem_univ _,rfl⟩
@[simp] theorem bIn (x : B) : b x ∈ Bs := mem_image.mpr ⟨x,mem_univ _,rfl⟩
@[simp] theorem notA (x : B) : b x ∉ As := by simp [As]
@[simp] theorem notB (x : A) : a x ∉ Bs := by simp [Bs]

theorem sizes : left.card = 3 ∧ core.card = 5 ∧ right.card = 4 := by
  have ca : As.card = 2 := (card_image_of_injective univ
    (show Function.Injective a from fun _ _ h => V.a.inj h)).trans (by simp [A])
  have cb : Bs.card = 3 := (card_image_of_injective univ
    (show Function.Injective b from fun _ _ h => V.b.inj h)).trans (by simp [B])
  have dis : Disjoint As Bs := by
    refine disjoint_left.mpr ?_
    intro x h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact notB u
  exact ⟨(card_insert_of_notMem (show l ∉ As by simp [As])).trans (by omega),
    (card_union_of_disjoint dis).trans (by omega),
    (card_insert_of_notMem (show r ∉ Bs by simp [Bs])).trans (by omega)⟩

def Forbidden (T : Finset V) := T.card = 4 ∧ (T ⊆ left ∨ T ⊆ core ∨ T ⊆ right)

theorem classified (T : Finset V) :
    Forbidden T ↔ T = right ∨ (∃ x, T = core.erase (a x)) ∨ ∃ y, T = core.erase (b y) := by
  have s := sizes
  have del (v : V) (h : v ∈ core) : Forbidden (core.erase v) :=
    ⟨(card_erase_of_mem h).trans (by omega),.inr (.inl (erase_subset ..))⟩
  constructor
  · rintro ⟨e,h|h|h⟩
    · have := card_le_card h; omega
    · obtain ⟨z,hz,n⟩ := exists_mem_notMem_of_card_lt_card (show T.card < core.card by omega)
      have eq := eq_of_subset_of_card_le (subset_erase.mpr ⟨h,n⟩)
        (by rw [card_erase_of_mem hz]; omega)
      rcases mem_union.mp hz with az|bz
      · obtain ⟨x,_,rfl⟩ := mem_image.mp az
        exact .inr (.inl ⟨x,eq⟩)
      · obtain ⟨y,_,rfl⟩ := mem_image.mp bz
        exact .inr (.inr ⟨y,eq⟩)
    · exact .inl (eq_of_subset_of_card_le h (by omega))
  · rintro (rfl|⟨x,rfl⟩|⟨y,rfl⟩)
    · exact ⟨s.2.2,.inr (.inr (Subset.refl _))⟩
    · exact del _ (by simp [core])
    · exact del _ (by simp [core])

/-- The fifth coordinate records deletions at the degree-two end. -/
abbrev Full := Del × (A → Prop)
def damage (F : Full) (T : Finset V) : Prop :=
  (F.1.aa ∧ ∀ u, a u ∈ T) ∨
  (∃ k, F.1.bb k ∧ ∀ i, i ≠ k → b i ∈ T) ∨
  (∃ u i, F.1.ab u i ∧ a u ∈ T ∧ b i ∈ T) ∨
  (∃ k, F.1.tail k ∧ r ∈ T ∧ b k ∈ T) ∨
  (∃ u, F.2 u ∧ l ∈ T ∧ a u ∈ T)

theorem rightRow (F : Full) :
    damage F right ↔ (∃ k, F.1.bb k) ∨ ∃ k, F.1.tail k := by
  simp [damage,right,Bs]

theorem omitA (F : Full) (x : A) :
    damage F (core.erase (a x)) ↔ (∃ k, F.1.bb k) ∨ ∃ k, F.1.ab (!x) k := by
  have no : ¬ ∀ u : A, u ≠ x := fun h => h x rfl
  have e : ∀ u : A, u ≠ x ↔ u = !x := fun _ => Bool.eq_not_iff.symm
  have nl : l ∉ core := by simp [core,As,Bs]
  have nr : r ∉ core := by simp [core,As,Bs]
  have ma (i : A) : a i ∈ core := by simp [core]
  have mb (i : B) : b i ∈ core := by simp [core]
  simp only [damage,mem_erase,ma,mb,nl,nr,V.a.injEq,ne_eq,not_false_eq_true,
    and_true,and_false,false_and,exists_false,or_false,reduceCtorEq,no]
  simp [e]

theorem omitB (F : Full) (x : B) :
    damage F (core.erase (b x)) ↔
      F.1.aa ∨ F.1.bb x ∨ ∃ u j, j ≠ x ∧ F.1.ab u j := by
  have test (k : B) : (∀ i : B, i ≠ k → i ≠ x) ↔ k = x :=
    ⟨fun h => by_contra fun n => h x (Ne.symm n) rfl,fun e => e ▸ fun _ h => h⟩
  have nl : l ∉ core := by simp [core,As,Bs]
  have nr : r ∉ core := by simp [core,As,Bs]
  have ma (i : A) : a i ∈ core := by simp [core]
  have mb (i : B) : b i ∈ core := by simp [core]
  simp [damage,nl,nr,ma,mb,test,and_comm]

theorem allFour (F : Full) : (∀ T, Forbidden T → damage F T) ↔ Hit F.1 := by
  constructor
  · intro h
    refine ⟨fun u => ?_,fun i => (omitB F i).mp (h _ ((classified _).mpr (.inr (.inr ⟨i,rfl⟩)))),
      (rightRow F).mp (h _ ((classified _).mpr (.inl rfl)))⟩
    simpa using (omitA F (!u)).mp (h _ ((classified _).mpr (.inr (.inl ⟨!u,rfl⟩))))
  · intro h T t
    rcases (classified T).mp t with rfl|⟨x,rfl⟩|⟨y,rfl⟩
    · exact (rightRow F).mpr h.2.2
    · exact (omitA F x).mpr (h.1 _)
    · exact (omitB F y).mpr (h.2.1 y)

def pre (f : Bool) (F : Full) :=
  Pred f F.1 ∧ if f then ∀ u, ¬ F.2 u else ∃ u, ¬ F.2 u

def leD (E F : Full) := Sub E.1 F.1 ∧ ∀ u, E.2 u → F.2 u
def Survives (f : Bool) (F : Full) :=
  pre f F ∧ (∀ T, Forbidden T → damage F T) ∧
  ∀ E, leD E F → (∀ T, Forbidden T → damage E T) → E = F

def complete (D : Del) : Full := (D,fun _ => False)

theorem predDown {E D : Del} (s : Sub E D) (f : Bool) (p : Pred f D) : Pred f E := by
  cases f with
  | true =>
    obtain ⟨k,n⟩ := p.2
    exact ⟨fun i => let ⟨u,m⟩ := p.1 i; ⟨u,fun t => m (s.2.2.1 u i t)⟩,
      k,fun t => n (s.2.2.2 k t)⟩
  | false =>
    exact ⟨fun u => let ⟨i,m⟩ := p.1 u; ⟨i,fun t => m (s.2.2.1 u i t)⟩,
      fun k t => p.2 k (s.2.2.2 k t)⟩

theorem restore (f : Bool) (F : Full) :
    Survives f F ↔ Candidate f F.1 ∧ complete F.1 = F := by
  constructor
  · rintro ⟨p,h,m⟩
    have hp := (allFour F).mp h
    exact ⟨⟨hp,p.1,fun E eh _ s => congrArg Prod.fst (m (complete E)
      ⟨s,fun _ t => t.elim⟩ ((allFour _).mpr eh))⟩,
      m (complete F.1) ⟨⟨id,fun _ => id,fun _ _ => id,fun _ => id⟩,fun _ t => t.elim⟩
        ((allFour _).mpr hp)⟩
  · rintro ⟨c,eq⟩
    rw [← eq]
    refine ⟨⟨c.2.1,?_⟩,(allFour _).mpr c.1,?_⟩
    · cases f
      · exact ⟨true,id⟩
      · exact fun _ => id
    · intro E sub h
      exact Prod.ext (c.2.2 E.1 ((allFour _).mp h) (predDown sub.1 f c.2.1) sub.1)
        (funext fun u => propext ⟨sub.2 u,fun t => t.elim⟩)

def survivorEquiv (f : Bool) :
    {D // Candidate f D} ≃ {F // Survives f F} where
  toFun D := ⟨complete D.val,(restore _ _).mpr ⟨D.property,rfl⟩⟩
  invFun F := ⟨F.val.1,((restore _ _).mp F.property).1⟩
  left_inv _ := rfl
  right_inv F := Subtype.ext ((restore _ _).mp F.property).2

theorem table :
    Nat.card {F // Survives true F} = 40 ∧ Nat.card {F // Survives false F} = 22 :=
  ⟨(Nat.card_congr (survivorEquiv true)).symm.trans forward,
    (Nat.card_congr (survivorEquiv false)).symm.trans reversed⟩

end Orb.Matching
