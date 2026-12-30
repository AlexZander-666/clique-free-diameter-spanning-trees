import PathsB
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {w d r h t : ℕ} {F : List Net → Prop} {A : Type}
  {ok : A → Prop} {family : A → Band d}

def cls {U : Type} (G : SimpleGraph U) : (V : Type) → SimpleGraph V → Prop :=
  fun _ H => Nonempty (H ≃g G)

def actual (w d r t : ℕ) (C : (V : Type) → SimpleGraph V → Prop) :=
  ∃ (U : Type) (_ : Finite U) (G : SimpleGraph U), Admissible w d r G ∧ tau G = t ∧ cls G = C

def Matches (w d r t : ℕ) (ok : A → Prop) (family : A → Band d) :=
  actual w d r t = fun C => ∃ a, ok a ∧ Class (family a) = C

def Realizes (h d : ℕ) (F : List Net → Prop) (B : Band d) :=
  ∃ L x, F L ∧ Budget L h d x ∧ Nonempty ((build L x).G ≃g B.G)

theorem eqClass {V : Type} {G : SimpleGraph V} {B : Band d} (e : G ≃g B.G) :
    Class B = cls G :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨g⟩ => ⟨g.trans e.symm⟩,fun ⟨g⟩ => ⟨g.trans e⟩⟩

theorem transfer (z : Solution w d r h t F)
    (fwd : ∀ L x, F L → Budget L h d x →
      ∃ a, ok a ∧ Nonempty ((build L x).G ≃g (family a).G))
    (back : ∀ a, ok a → Realizes h d F (family a)) :
    Matches w d r t ok family := by
  funext C
  apply propext
  constructor
  · rintro ⟨U,fin,G,g,q,rfl⟩
    obtain ⟨L,x,p,b,⟨e⟩⟩ := (z.exact G).mp ⟨g,q⟩
    obtain ⟨a,y,⟨k⟩⟩ := fwd L x p b
    exact ⟨a,y,eqClass (e.symm.trans k)⟩
  · rintro ⟨a,y,rfl⟩
    obtain ⟨L,x,p,b,⟨e⟩⟩ := back a y
    obtain ⟨g,q⟩ := (z.all_lengths L p).2 x b
    exact ⟨_,inferInstance,_,g,q,(eqClass e).symm⟩

theorem count (m : Matches w d r t ok family) {n : ℕ} (e : Nat.card (Classes ok family) = n) :
    Nat.card (Subtype (actual w d r t)) = n := by
  unfold Matches at m
  rw [m]
  exact e

theorem money (P : Net) (x : Vec) :
    Budget [P] h d x ↔ h + (x 0 + x 1) = d := by
  simp [Budget,Finset.sum_range_succ]

theorem money2 (P Q : Net) (x : Vec) :
    Budget [P,Q] h d x ↔ h + (x 0 + x 1 + x 2) = d := by
  simp [Budget,Finset.sum_range_succ]

def lengths (a c : ℕ) : Vec := push (a-1) (push (c-1) nilVec)

theorem singleTransfer {W : Net → Prop} (z : Solution w d r h t (Solo W))
    (fwd : ∀ P (x : Vec), W P → h + (x 0 + x 1) = d →
      ∃ a, ok a ∧ Nonempty ((build [P] x).G ≃g (family a).G))
    (back : ∀ a, ok a → ∃ (P : Net) (x : Vec), W P ∧ h + (x 0 + x 1) = d ∧
      Nonempty ((build [P] x).G ≃g (family a).G)) : Matches w d r t ok family :=
  transfer z (fun _ x ⟨P,e,p⟩ => by subst e; exact fun b => fwd P x p ((money P x).mp b))
    fun a y => let ⟨P,x,p,b,g⟩ := back a y; ⟨[P],x,⟨P,rfl,p⟩,(money P x).mpr b,g⟩
end Bridge
