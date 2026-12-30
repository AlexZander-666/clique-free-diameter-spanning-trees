import Labels

namespace Orb
open SimpleGraph
variable {d n : ℕ} {A I : Type} {ok : A → Prop} {family : A → Band d} {rep : I → A}

def Band.reverse (P : Band d) : Band d where
  extra i := P.extra (d-i)
  cut i := P.cut (d-i)
  left := P.right
  right := by rw [Nat.sub_self]; exact P.left
  room _ := P.room _

def Band.order (P : Band d) (b : Bool) := if b then P.reverse else P

def Band.natural (P : Band d) : P.Labels :=
  ⟨fun _ => 0,fun _ => 1,fun i h => ⟨Nat.zero_le _,P.room i h,Nat.zero_ne_one⟩⟩

noncomputable def Band.orientIso (P : Band d) (b : Bool) : (P.order b).G ≃g P.G := by
  cases b
  · exact Iso.refl
  · exact Band.transport _ _ (b := true) fun _ _ => ⟨rfl,Iff.rfl⟩

/-- Include both presentations, arbitrary missing pairs and all unrooted copies. -/
def InFamily (ok : A → Prop) (family : A → Band d) {V : Type} (H : SimpleGraph V) :=
  ∃ x, ok x ∧ ∃ b, ∃ L : ((family x).order b).Labels, Nonempty (H ≃g L.graph)

theorem copies (c : Census ok family rep n) {V : Type} (H : SimpleGraph V) :
    InFamily ok family H ↔ ∃! i, Nonempty (H ≃g (family (rep i)).G) := by
  constructor
  · rintro ⟨x,hx,b,L,⟨f⟩⟩
    obtain ⟨i,⟨g⟩⟩ := c.2.2.1 x hx
    let e := ((f.trans L.standard).trans ((family x).orientIso b)).trans g
    exact ⟨i,⟨e⟩,fun j ⟨t⟩ => c.2.2.2 j i ⟨t.symm.trans e⟩⟩
  · rintro ⟨i,⟨e⟩,_⟩
    exact ⟨rep i,c.2.1 i,false,(family (rep i)).natural,
      ⟨e.trans (family (rep i)).natural.standard.symm⟩⟩

/-- The number counts actual graph isomorphism classes: represent an orbit
    by the predicate of being isomorphic, with no preferred labelling. -/
def Class (P : Band d) : (V : Type) → SimpleGraph V → Prop :=
  fun _ H => Nonempty (H ≃g P.G)

def Classes (ok : A → Prop) (family : A → Band d) :=
  {C : (V : Type) → SimpleGraph V → Prop // ∃ x, ok x ∧ Class (family x) = C}

theorem classEq (P Q : Band d) :
    Class P = Class Q ↔ Nonempty (P.G ≃g Q.G) := by
  constructor
  · intro e
    exact (congrFun (congrFun e P.V) P.G).mp ⟨Iso.refl⟩
  · rintro ⟨e⟩
    funext V H
    exact propext ⟨fun ⟨g⟩ => ⟨g.trans e⟩,fun ⟨g⟩ => ⟨g.trans e.symm⟩⟩

theorem card (c : Census ok family rep n) : Nat.card (Classes ok family) = n :=
  let f : I → Classes ok family := fun i => ⟨Class (family (rep i)),rep i,c.2.1 i,rfl⟩
  have inj : Function.Injective f := fun i j e => c.2.2.2 i j
    ((classEq ..).mp (congrArg Subtype.val e))
  have sur : Function.Surjective f := fun ⟨_,x,hx,e⟩ =>
    let ⟨i,w⟩ := c.2.2.1 x hx
    ⟨i,Subtype.ext (((classEq ..).mpr w).symm.trans e)⟩
  (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans c.1

theorem fromTriples (x : Ends d) :
    (∃! b : ℕ, 0 < b ∧ x.a+b+x.c = d-1) ↔ x.a+x.c ≤ d-2 := by
  have := x.left
  constructor
  · rintro ⟨b,⟨p,e⟩,_⟩; omega
  · intro h
    exact ⟨d-1-x.a-x.c,⟨by omega,by omega⟩,fun b hb => by omega⟩

def pathBand (d : ℕ) : Band d := ⟨fun _ => 0,fun _ => False,rfl,rfl,fun _ h => h.elim⟩

theorem pathCount (d : ℕ) :
    Nat.card (Classes (fun _ : Unit => True) (fun _ => pathBand d)) = 1 :=
  card (rep := id) ⟨by simp,fun _ => trivial,fun x _ => ⟨x,⟨Iso.refl⟩⟩,
    fun _ _ _ => Subsingleton.elim ..⟩

theorem throughTwo (hd : 3 ≤ d) :
    Nat.card (Classes (fun x : Ends d => x.a+x.c = d) (fun x => x.pairs true false)) = d/2 ∧
    Nat.card (Classes (fun _ : Bool => True) shortPair) = 1 ∧
    Nat.card (Classes (fun x : Ends d => x.a+x.c = d-1) (fun x => x.pairs true false)) = (d-1)/2 ∧
    (4 ≤ d → Nat.card (Classes (fun x : Ends d => x.a+x.c ≤ d-2)
      (fun x => x.pairs false false)) = (d-2)^2/4) :=
  ⟨card (block hd _ le_rfl _),card shortPairClass,card (block hd _ (Nat.sub_le ..) _),
    fun h => card (separated h)⟩

theorem three (hd : 3 ≤ d) :
    Nat.card (Classes (fun _ : Unit => True) (fun _ => short.mixed true true)) = 1 ∧
    Nat.card (Classes (fun _ : Bool => True) (fun b => short.mixed b (!b))) = 2 ∧
    (4 ≤ d → ∀ m, Nat.card (Classes (fun x : Ends d => x.a+x.c = d-2)
      (fun x => x.pairs true m)) = (d-2)/2) ∧
    Nat.card (Classes (fun x : Ends d => x.a+x.c = d-1)
      (fun x => x.mixed false false)) = d-2 :=
  ⟨card oneClass,card twoClasses,fun _ m => card (block hd _ (Nat.sub_le ..) m),card (oriented hd)⟩

end Orb
