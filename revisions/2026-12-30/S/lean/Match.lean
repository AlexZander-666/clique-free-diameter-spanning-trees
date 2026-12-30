import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

namespace Orb.Matching

abbrev B := Fin 3
abbrev A := Bool

/-- Coordinates of a deletion in the band. bb i is the edge of B opposite i.
    The outside A-singleton edges may always be restored: they are in no K4. -/
@[ext] structure Del where
  aa : Prop
  bb : B → Prop
  ab : A → B → Prop
  tail : B → Prop

def Sub (D E : Del) : Prop :=
  (D.aa → E.aa) ∧ (∀ i, D.bb i → E.bb i) ∧ (∀ a i, D.ab a i → E.ab a i) ∧
    (∀ i, D.tail i → E.tail i)

/-- Core K4s omitting one A or one B, followed by B plus the singleton. -/
def Hit (D : Del) : Prop :=
  (∀ a, (∃ i, D.bb i) ∨ ∃ i, D.ab a i) ∧
  (∀ i, D.aa ∨ D.bb i ∨ ∃ a j, j ≠ i ∧ D.ab a j) ∧
  ((∃ i, D.bb i) ∨ ∃ i, D.tail i)

/-- true for 1231 and false for 1321. -/
def Pred (f : Bool) (D : Del) : Prop :=
  if f then (∀ i, ∃ a, ¬ D.ab a i) ∧ ∃ i, ¬ D.tail i
  else (∀ a, ∃ i, ¬ D.ab a i) ∧ ∀ i, ¬ D.tail i

def Candidate (f : Bool) (D : Del) : Prop :=
  Hit D ∧ Pred f D ∧ ∀ E, Hit E → Pred f E → Sub E D → E = D

def star (k : B) : Del := ⟨True,(· = k),fun _ _ => False,fun _ => False⟩
def tri : Del := ⟨False,fun _ => True,fun _ _ => False,fun _ => False⟩
def one (k : B) (a : A) : Del :=
  ⟨False,(· = k),fun b i => i = k ∧ b = a,fun _ => False⟩

abbrev Rows (k : B) := {i : B // i ≠ k} → A
def two (k : B) (p : Rows k) : Del :=
  ⟨False,(· = k),fun b i => ∃ e : i ≠ k, b = p ⟨i,e⟩,fun _ => False⟩
def extra (p : A ↪ B) (k : B) : Del :=
  ⟨False,fun _ => False,fun b i => i = p b,(· = k)⟩

theorem other (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j :=
  if h : 0 ≠ i ∧ 0 ≠ j then ⟨0,h⟩ else
  if g : 1 ≠ i ∧ 1 ≠ j then ⟨1,g⟩ else ⟨2,by omega⟩

theorem within {D E : Del} (h : Sub D E) (g : Sub E D) : D = E :=
  Del.ext (propext ⟨h.1,g.1⟩) (funext fun i => propext ⟨h.2.1 i,g.2.1 i⟩)
    (funext fun a => funext fun i => propext ⟨h.2.2.1 a i,g.2.2.1 a i⟩)
    (funext fun i => propext ⟨h.2.2.2 i,g.2.2.2 i⟩)

theorem commonPred {D : Del} (e : ∀ i, ¬ D.tail i)
    (col : ∀ a b i, D.ab a i → D.ab b i → a = b)
    (free : ∃ i, ∀ b, ¬ D.ab b i) (f : Bool) : Pred f D := by
  obtain ⟨j,h⟩ := free
  cases f with
  | false => exact ⟨fun a => ⟨j,h a⟩,e⟩
  | true =>
    refine ⟨fun i => ?_,⟨j,e j⟩⟩
    by_cases t : D.ab true i
    · exact ⟨false,fun z => Bool.false_ne_true (col _ _ i z t)⟩
    · exact ⟨true,t⟩

theorem sole {D : Del} (k : B) (h : Hit D)
    (b : ∀ i, D.bb i → i = k) (t : ∀ i, ¬ D.tail i) : D.bb k :=
  h.2.2.elim (fun ⟨i,e⟩ => (b i e) ▸ e) (fun ⟨i,e⟩ => (t i e).elim)

theorem force {D : Del} (h : Hit D) (i : B) (a : ¬ D.aa) (b : ¬ D.bb i) :
    ∃ r j, j ≠ i ∧ D.ab r j :=
  ((h.2.1 i).resolve_left a).resolve_left b

theorem starOK (k : B) (f : Bool) : Candidate f (star k) := by
  refine ⟨⟨fun _ => .inl ⟨k,rfl⟩,fun _ => .inl trivial,.inl ⟨k,rfl⟩⟩,
    commonPred (D := star k) (fun _ => id) (fun _ _ _ e => e.elim) ⟨k,fun _ => id⟩ f,?_⟩
  intro D h _ s
  have bk := sole k h s.2.1 s.2.2.2
  obtain ⟨i,n,_⟩ := other k k
  have aa : D.aa := by
    by_contra na
    obtain ⟨a,j,_,e⟩ := force h i na (fun z => n (s.2.1 _ z))
    exact s.2.2.1 a j e
  exact within s ⟨fun _ => aa,fun i e => (show i = k from e).symm ▸ bk,
    fun _ _ e => e.elim,fun _ e => e.elim⟩

theorem triOK (f : Bool) : Candidate f tri := by
  refine ⟨⟨fun _ => .inl ⟨0,trivial⟩,fun _ => .inr (.inl trivial),.inl ⟨0,trivial⟩⟩,
    commonPred (D := tri) (fun _ => id) (fun _ _ _ e => e.elim) ⟨0,fun _ => id⟩ f,?_⟩
  intro D h _ s
  refine within s ⟨fun e => e.elim,fun i _ => ?_,fun _ _ e => e.elim,fun _ e => e.elim⟩
  by_contra nb
  obtain ⟨a,j,_,e⟩ := force h i s.1 nb
  exact s.2.2.1 a j e

theorem oneOK (k : B) (a : A) (f : Bool) : Candidate f (one k a) := by
  obtain ⟨i,n,_⟩ := other k k
  refine ⟨⟨fun _ => .inl ⟨k,rfl⟩,fun j => .inr (if g : j = k then .inl g else
    .inr ⟨a,k,Ne.symm g,rfl,rfl⟩),.inl ⟨k,rfl⟩⟩, commonPred (D := one k a) (fun _ => id)
    (fun _ _ _ e e' => e.2.trans e'.2.symm) ⟨i,fun _ e => n e.1⟩ f,?_⟩
  intro D h _ s
  have bk := sole k h s.2.1 s.2.2.2
  obtain ⟨b,j,_,e⟩ := force h i s.1 (fun z => n (s.2.1 _ z))
  have q := s.2.2.1 b j e
  refine within s ⟨fun g => g.elim,fun l t => (show l = k from t).symm ▸ bk,
    fun c l t => ?_,fun _ g => g.elim⟩
  exact (congrArg₂ D.ab (q.2.trans t.2.symm) (q.1.trans t.1.symm)).mp e

theorem third (i j k l : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (li : l ≠ i) (lj : l ≠ j) : l = k := by omega

theorem twoOK (k : B) (p : Rows k) (f : Bool) : Candidate f (two k p) := by
  refine ⟨⟨fun _ => .inl ⟨k,rfl⟩,fun i => .inr (.inr ?_),.inl ⟨k,rfl⟩⟩,
    commonPred (D := two k p) (fun _ => id)
      (fun _ _ _ ⟨_,e⟩ ⟨_,e'⟩ => e.trans e'.symm)
      ⟨k,fun _ ⟨ne,_⟩ => ne rfl⟩ f,?_⟩
  · obtain ⟨j,n,m⟩ := other i k
    exact ⟨p ⟨j,m⟩,j,n,m,rfl⟩
  · intro D h _ s
    have bk := sole k h s.2.1 s.2.2.2
    refine within s ⟨fun g => g.elim,fun l t => (show l = k from t).symm ▸ bk,
      fun c l t => ?_,fun _ g => g.elim⟩
    obtain ⟨nl,rfl⟩ := t
    obtain ⟨i,ni,il⟩ := other k l
    obtain ⟨b,j,nj,e⟩ := force h i s.1 (fun z => ni (s.2.1 _ z))
    obtain ⟨nk,rfl⟩ := s.2.2.1 b j e
    have eq := third i k l j ni il nl.symm nj nk
    subst j
    exact e

theorem extraOK (p : A ↪ B) (k : B) : Candidate true (extra p k) := by
  refine ⟨⟨fun a => .inr ⟨p a,rfl⟩,fun i => .inr (.inr ?_),.inr ⟨k,rfl⟩⟩,
    ⟨fun i => ?_,?_⟩,?_⟩
  · by_cases e : p true = i
    · exact ⟨false,p false,fun h => Bool.false_ne_true (p.injective (h.trans e.symm)),rfl⟩
    · exact ⟨true,p true,e,rfl⟩
  · by_cases e : i = p true
    · exact ⟨false,fun h => Bool.false_ne_true (p.injective (Eq.trans (Eq.symm h) e))⟩
    · exact ⟨true,e⟩
  · obtain ⟨i,n,_⟩ := other k k
    exact ⟨i,n⟩
  · intro D h _ s
    have no : ¬ ∃ i, D.bb i := fun ⟨i,b⟩ => s.2.1 i b
    refine within s ⟨fun g => g.elim,fun _ g => g.elim,fun a i e => ?_,fun i e => ?_⟩
    · obtain ⟨j,t⟩ := (h.1 a).resolve_left no
      exact (congrArg (D.ab a) (Eq.trans (s.2.2.1 a j t) (Eq.symm e))).mp t
    · obtain ⟨j,t⟩ := h.2.2.resolve_left no
      exact (congrArg D.tail (Eq.trans (s.2.2.2 j t) (Eq.symm e))).mp t

abbrev Common := B ⊕ Unit ⊕ (B × A) ⊕ (Σ k : B, Rows k)
abbrev New := (A ↪ B) × B
def decode : Common → Del
  | .inl k => star k
  | .inr (.inl _) => tri
  | .inr (.inr (.inl (k,a))) => one k a
  | .inr (.inr (.inr ⟨k,p⟩)) => two k p

theorem decodeOK (f : Bool) (c : Common) : Candidate f (decode c) :=
  match c with
  | .inl k => starOK k f
  | .inr (.inl _) => triOK f
  | .inr (.inr (.inl (k,a))) => oneOK k a f
  | .inr (.inr (.inr ⟨k,p⟩)) => twoOK k p f

theorem uniqueBB {k j : B} {D E : Del} (a : D.bb k) (b : ∀ i, E.bb i → i = j)
    (e : D = E) : k = j := b k (e ▸ a)

theorem allVsOne {k : B} {D : Del} (h : ∀ i, D.bb i → i = k) (e : tri = D) : False :=
  let ⟨i,ne,_⟩ := other k k
  ne (h i (e ▸ (show tri.bb i from trivial)))

theorem oneVsTwo {k j : B} {a : A} {p : Rows j} (e : one k a = two j p) : False :=
  have eq : k = j := uniqueBB (D := one k a) (E := two j p) rfl (fun _ => id) e
  let ⟨n,_⟩ := (congrArg (fun D : Del => D.ab a k) e).mp ⟨rfl,rfl⟩
  n eq

theorem decodeInj : Function.Injective decode := by
  rintro (k|(_|⟨j,a⟩|⟨l,p⟩)) (k'|(_|⟨j',a'⟩|⟨l',p'⟩)) h
  all_goals simp only [decode] at h
  all_goals try exact False.elim (oneVsTwo h)
  all_goals try exact False.elim (oneVsTwo h.symm)
  all_goals try exact False.elim (allVsOne (fun _ => id) h)
  all_goals try exact False.elim (allVsOne (fun _ => id) h.symm)
  all_goals try exact False.elim ((congrArg Del.aa h).mp trivial)
  all_goals try exact False.elim ((congrArg Del.aa h).mpr trivial)
  all_goals try rfl
  · exact congrArg Sum.inl (uniqueBB (D := star k) (E := star k') rfl (fun _ => id) h)
  · have t := (congrArg (fun D : Del => D.ab a j) h).mp ⟨rfl,rfl⟩
    rw [t.1,t.2]
  · have eq : l = l' := uniqueBB (D := two l p) (E := two l' p') rfl (fun _ => id) h
    subst l'
    have same : p = p' := by
      funext i
      obtain ⟨_,t⟩ := (congrArg (fun D : Del => D.ab (p i) i.val) h).mp ⟨i.property,rfl⟩
      exact t
    rw [same]

theorem decodeCover {f : Bool} {D : Del} (h : Candidate f D) (bb : ∃ i, D.bb i) :
    ∃ c, decode c = D := by
  obtain ⟨k,bk⟩ := bb
  have take (c : Common) (s : Sub (decode c) D) : ∃ c, decode c = D :=
    ⟨c,h.2.2 _ (decodeOK f c).1 (decodeOK f c).2.1 s⟩
  by_cases aa : D.aa
  · exact take (.inl k) ⟨fun _ => aa,fun i e => (show i = k from e).symm ▸ bk,
      fun _ _ g => g.elim,fun _ g => g.elim⟩
  by_cases common : ∃ i a, D.bb i ∧ D.ab a i
  · obtain ⟨i,a,b,e⟩ := common
    exact take (.inr (.inr (.inl (i,a)))) ⟨fun z => z.elim,
      fun j t => (show j = i from t).symm ▸ b,
      fun _ _ t => (congrArg₂ D.ab t.2.symm t.1.symm).mp e,fun _ g => g.elim⟩
  by_cases full : ∀ i, D.bb i
  · exact take (.inr (.inl ())) ⟨fun g => g.elim, fun i _ => full i,
      fun _ _ g => g.elim,fun _ g => g.elim⟩
  obtain ⟨i,n⟩ := not_forall.mp full
  obtain ⟨a,j,_,e⟩ := force h.1 i aa n
  have nj : ¬ D.bb j := fun t => common ⟨j,a,t,e⟩
  obtain ⟨b,l,lj,g⟩ := force h.1 j aa nj
  have jk : j ≠ k := fun t => nj (t.symm ▸ bk)
  have lk : l ≠ k := fun t => common ⟨l,b,t.symm ▸ bk,g⟩
  have sel : ∀ z : {u : B // u ≠ k}, ∃ r, D.ab r z.val := by
    intro z
    by_cases zl : z.val = l
    · exact ⟨b,zl.symm ▸ g⟩
    by_cases zj : z.val = j
    · exact ⟨a,zj.symm ▸ e⟩
    exact (z.property (third l j k z.val lj lk jk zl zj)).elim
  let p : Rows k := fun z => (sel z).choose
  exact take (.inr (.inr (.inr ⟨k,p⟩))) ⟨fun z => z.elim,
    fun u t => (show u = k from t).symm ▸ bk,
    fun _ u ⟨q,t⟩ => t.symm ▸ (sel ⟨u,q⟩).choose_spec,fun _ z => z.elim⟩

theorem extraCover {f : Bool} {D : Del} (h : Candidate f D) (no : ¬ ∃ i, D.bb i) :
    f = true ∧ ∃ p k, extra p k = D := by
  obtain ⟨k,tk⟩ := h.1.2.2.resolve_left no
  cases f with
  | false => exact (h.2.1.2 k tk).elim
  | true =>
    have row := fun a => (h.1.1 a).resolve_left no
    let u := fun a => (row a).choose
    have edge (a) : D.ab a (u a) := (row a).choose_spec
    have inj : Function.Injective u := by
      intro a b e
      obtain ⟨c,g⟩ := h.2.1.1 (u a)
      have ca : c ≠ a := fun t => g (t.symm ▸ edge a)
      have cb : c ≠ b := fun t => g ((congrArg₂ D.ab t.symm e.symm).mp (edge b))
      exact (Bool.eq_not_of_ne ca.symm).trans (Bool.eq_not_of_ne cb.symm).symm
    let p : A ↪ B := ⟨u,inj⟩
    exact ⟨rfl,p,k,h.2.2 _ (extraOK p k).1 (extraOK p k).2.1 ⟨fun z => z.elim,
      fun _ z => z.elim,fun a i t => (show i = u a from t).symm ▸ edge a,
      fun i t => (show i = k from t).symm ▸ tk⟩⟩

def both : Common ⊕ New → Del := Sum.elim decode (fun u => extra u.1 u.2)

theorem distinct (c : Common) (p : A ↪ B) (k : B) (e : decode c = extra p k) : False :=
  (show Pred false (extra p k) from e ▸ (decodeOK false c).2.1).2 k rfl

theorem bothInj : Function.Injective both := by
  rintro (c|⟨p,k⟩) (b|⟨q,j⟩) h
  · exact congrArg Sum.inl (decodeInj h)
  · exact (distinct c q j h).elim
  · exact (distinct b p k h.symm).elim
  · have e : p = q := Function.Embedding.ext fun a =>
      (congrArg (fun D : Del => D.ab a (p a)) h).mp rfl
    have t : k = j := (congrArg (fun D : Del => D.tail k) h).mp rfl
    rw [e,t]

theorem equivCount {I : Type} (u : I → Del) (inj : Function.Injective u) (f : Bool)
    (ok : ∀ i, Candidate f (u i)) (all : ∀ D, Candidate f D → ∃ i, u i = D) :
    Nat.card {D // Candidate f D} = Nat.card I :=
  let g : I → {D // Candidate f D} := fun i => ⟨u i,ok i⟩
  (Nat.card_congr (Equiv.ofBijective g
    ⟨fun _ _ h => inj (congrArg Subtype.val h),
      fun D => let ⟨i,h⟩ := all _ D.property; ⟨i,Subtype.ext h⟩⟩)).symm

theorem commonCount : Nat.card Common = 22 := by
  have size (k : B) : Nat.card (Rows k) = 4 := by
    rw [Rows,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun i : B => i = k)]
    simp [A,B]
  unfold Common
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_sigma]
  simp only [size]
  simp [A,B]

theorem six : Nat.card (A ↪ B) = 6 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq]
  simp [A,B]

theorem eighteen : Nat.card New = 18 := by
  rw [New,Nat.card_prod,six,Nat.card_fin]

theorem reversed : Nat.card {D // Candidate false D} = 22 := by
  rw [equivCount decode decodeInj false (decodeOK false) _,commonCount]
  intro D h
  by_cases t : ∃ i, D.bb i
  · exact decodeCover h t
  · exact (Bool.false_ne_true (extraCover h t).1).elim

theorem forward : Nat.card {D // Candidate true D} = 40 := by
  have ok (i : Common ⊕ New) : Candidate true (both i) :=
    Sum.rec (decodeOK true) (fun u => extraOK u.1 u.2) i
  rw [equivCount both bothInj true ok _,Nat.card_sum,commonCount,eighteen]
  · intro D h
    by_cases t : ∃ i, D.bb i
    · obtain ⟨c,e⟩ := decodeCover h t
      exact ⟨.inl c,e⟩
    · obtain ⟨p,k,e⟩ := (extraCover h t).2
      exact ⟨.inr (p,k),e⟩

theorem newIff (D : Del) :
    Candidate true D ∧ ¬ Candidate false D ↔ ∃ p k, extra p k = D := by
  constructor
  · rintro ⟨h,n⟩
    by_cases t : ∃ i, D.bb i
    · obtain ⟨c,rfl⟩ := decodeCover h t
      exact (n (decodeOK false c)).elim
    · exact (extraCover h t).2
  · rintro ⟨p,k,rfl⟩
    exact ⟨extraOK p k,fun z => z.2.1.2 k rfl⟩

def matchTo (i : B) (hi : i ≠ 0) : A ↪ B where
  toFun a := if a then i else 0
  inj' := by
    intro a b e
    by_cases u : a = true <;> by_cases v : b = true <;>
      simp_all [Ne.symm hi]

theorem share :
    ∃ p q : A ↪ B, p ≠ q ∧ (extra p 0).ab false 0 ∧ (extra q 1).ab false 0 ∧
    Candidate true (extra p 0) ∧ Candidate true (extra q 1) :=
  ⟨matchTo 1 (by decide),matchTo 2 (by decide),fun e =>
    (show (1 : Fin 3) ≠ 2 by decide) (congrArg (fun p : A ↪ B => p true) e),
    rfl,rfl,extraOK ..,extraOK ..⟩

theorem collision (k : B) (D : Del) (h : ∀ a, D.ab a k) : ¬ Pred true D :=
  fun p => let ⟨a,no⟩ := p.1 k; no (h a)

end Orb.Matching
