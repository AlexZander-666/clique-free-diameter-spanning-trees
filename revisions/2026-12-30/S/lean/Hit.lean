import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/- Finite, executable version of (4), for any family of forbidden edge sets. -/
namespace G32.Hit
open Finset
variable {E : Type} [DecidableEq E]

def thin (H : Finset (Finset E)) :=
  H.filter fun F => ∀ G ∈ H, G ⊆ F → G = F

def addEdge (H : Finset (Finset E)) (B : Finset E) :=
  H.biUnion fun F => B.image fun e => insert e F

def solve : List (Finset E) → Finset (Finset E)
  | [] => {∅}
  | B :: L => thin (addEdge (solve L) B)

def hits (L : List (Finset E)) (F : Finset E) : Prop :=
  ∀ B ∈ L, ∃ e ∈ B, e ∈ F

def below (H : Finset (Finset E)) (F : Finset E) : Prop := ∃ G ∈ H, G ⊆ F

theorem thin_iff (H : Finset (Finset E)) (F : Finset E) :
    below (thin H) F ↔ below H F := by
  constructor
  · rintro ⟨G,h,a⟩
    exact ⟨G,(mem_filter.mp h).1,a⟩
  · rintro ⟨G,h,a⟩
    let A := H.filter (· ⊆ F)
    have ne : A.Nonempty := ⟨G,mem_filter.mpr ⟨h,a⟩⟩
    obtain ⟨T,m,l⟩ := exists_min_image A Finset.card ne
    obtain ⟨t,u⟩ := mem_filter.mp m
    refine ⟨T,mem_filter.mpr ⟨t,?_⟩,u⟩
    exact fun S s b => eq_of_subset_of_card_le b
      (l S (mem_filter.mpr ⟨s,Subset.trans b u⟩))

theorem full (L : List (Finset E)) (F : Finset E) : below (solve L) F ↔ hits L F := by
  induction L with
  | nil => simp [solve,below,hits]
  | cons B L ih =>
    rw [solve,thin_iff]
    constructor
    · rintro ⟨T,t,s⟩
      obtain ⟨G,g,h⟩ := mem_biUnion.mp t
      obtain ⟨e,b,rfl⟩ := mem_image.mp h
      have a := insert_subset_iff.mp s
      intro C c
      rcases List.mem_cons.mp c with rfl|k
      · exact ⟨e,b,a.1⟩
      · exact ih.mp ⟨G,g,a.2⟩ C k
    · intro h
      obtain ⟨e,b,z⟩ := h B (List.mem_cons_self ..)
      obtain ⟨G,g,s⟩ := ih.mpr (fun C k => h C (List.mem_cons_of_mem _ k))
      exact ⟨insert e G,mem_biUnion.mpr ⟨G,g,mem_image.mpr ⟨e,b,rfl⟩⟩,
        insert_subset_iff.mpr ⟨z,s⟩⟩

theorem antichain (L : List (Finset E)) {G F : Finset E}
    (g : G ∈ solve L) (f : F ∈ solve L) (s : G ⊆ F) : G = F := by
  cases L with
  | nil => exact (mem_singleton.mp g).trans (mem_singleton.mp f).symm
  | cons B L => exact (mem_filter.mp f).2 G (mem_filter.mp g).1 s

theorem hit_of_mem {L : List (Finset E)} {F : Finset E} (h : F ∈ solve L) : hits L F :=
  (full _ _).mp ⟨F,h,Subset.rfl⟩

/-- A predecessor test is downward closed on the DELETED edges.
    Edges outside the band never enter solve. -/
theorem filtered (L : List (Finset E)) (F : Finset E) (prev : Finset E → Prop)
    (down : ∀ G F, G ⊆ F → prev F → prev G) :
    (F ∈ solve L ∧ prev F) ↔
      hits L F ∧ prev F ∧ ∀ G, G ⊆ F → hits L G → prev G → G = F := by
  constructor
  · rintro ⟨h,a⟩
    refine ⟨hit_of_mem h,a,?_⟩
    intro G s g _
    obtain ⟨T,t,u⟩ := (full _ _).mpr g
    have e := antichain L t h (Subset.trans u s)
    exact Subset.antisymm s (e ▸ u : F ⊆ G)
  · rintro ⟨h,a,minimal⟩
    obtain ⟨T,t,u⟩ := (full _ _).mpr h
    have e := minimal T u (hit_of_mem t) (down T F u a)
    exact ⟨e ▸ t,a⟩

def prevOK (incoming : List (Finset E)) (F : Finset E) :=
  ∀ I ∈ incoming, ∃ e ∈ I, e ∉ F

theorem predecessor (L incoming : List (Finset E)) (F : Finset E) :
    (F ∈ solve L ∧ prevOK incoming F) ↔
      hits L F ∧ prevOK incoming F ∧
      ∀ G, G ⊆ F → hits L G → prevOK incoming G → G = F := by
  apply filtered
  intro G T s h I i
  obtain ⟨e,b,a⟩ := h I i
  exact ⟨e,b,fun g => a (s g)⟩

theorem sizeBound (L : List (Finset E)) (U : Finset E)
    (band : ∀ B ∈ L, B ⊆ U) : (solve L).card ≤ 2 ^ U.card := by
  have h : solve L ⊆ U.powerset := by
    intro F f
    apply mem_powerset.mpr
    have ht := hit_of_mem f
    have a : hits L (F ∩ U) := by
      intro B b
      obtain ⟨e,t,p⟩ := ht B b
      exact ⟨e,t,mem_inter.mpr ⟨p,band B b t⟩⟩
    obtain ⟨T,t,u⟩ := (full _ _).mpr a
    have e := antichain L t f (Subset.trans u inter_subset_left)
    rw [← e]
    exact Subset.trans u inter_subset_right
  exact (card_le_card h).trans_eq (card_powerset _)

end G32.Hit
