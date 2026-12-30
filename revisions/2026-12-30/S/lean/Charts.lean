import Standard
import Count25.Explicit
import Labels
open Count25 Count25.TreeDP Count25.Local Orb SimpleGraph
namespace Trees32

variable {d n : ℕ}

def fits (P : Band d) (m : V n → ℕ × ℕ) :=
  (∀ x, (m x).1 ≤ d ∧ (m x).2 ≤ P.extra (m x).1) ∧
  (∀ i : Fin (d+1), ∀ j : Fin (P.extra i + 1), ∃ x, m x = (i.val,j.val)) ∧
  (∀ x y, m x = m y → x = y)

instance decFits (P : Band d) (m : V n → ℕ × ℕ) : Decidable (fits P m) := by
  unfold fits
  infer_instance

def respects (P : Band d) (m : V n → ℕ × ℕ) (E : List (V n × V n)) :=
  ∀ x y, (((x,y) ∈ E ∨ (y,x) ∈ E) ∧ x ≠ y) ↔
    (m x).1 + 1 = (m y).1 ∨ (m y).1 + 1 = (m x).1 ∨
    ((m x).1 = (m y).1 ∧ (m x).2 ≠ (m y).2 ∧
      ¬ (P.cut (m x).1 ∧ (m x).2 + (m y).2 = 1))

instance decRespects (P : Band d) [DecidablePred P.cut] (m : V n → ℕ × ℕ) (E : List (V n × V n)) :
    Decidable (respects P m E) := by
  unfold respects
  infer_instance

theorem translate (P : Band d) (m : V n → ℕ × ℕ) (E : List (V n × V n))
    (hf : fits P m) (he : respects P m E) :
    Nonempty (graph E ≃g P.G) := by
  let f : V n → P.V := fun x => ⟨m x,hf.1 x⟩
  have inj : Function.Injective f := fun x y h => hf.2.2 x y (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,h⟩ := hf.2.1 ⟨y.val.1,Nat.lt_succ_of_le y.property.1⟩
      ⟨y.val.2,Nat.lt_succ_of_le y.property.2⟩
    exact ⟨x,Subtype.ext h⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩,?_⟩⟩
  intro x y
  exact (he x y).symm.trans (graphAdj E x y).symm

def linked (P : Band d) (E : List (V n × V n)) (k : ℕ) :=
  Nonempty (graph E ≃g P.G) ∧
  (∀ L : P.Labels, tau L.graph = k) ∧
  ∀ r, minor (lap id E) r = (k : ℤ)

theorem linkChart (P : Band d) (m : V n → ℕ × ℕ) (E : List (V n × V n)) (k : ℕ)
    (hf : fits P m) (he : respects P m E) (fr : fresh E = true) (score : tau (graph E) = k) :
    linked P E k := by
  obtain ⟨e⟩ := translate P m E hf he
  exact ⟨⟨e⟩,fun L => (tau_iso (L.standard.trans e.symm)).trans score,
    fun r => by rw [matrixTree r E fr,score]⟩

def singleEnd : Ends 2 := ⟨1,1,by decide,by decide,by decide⟩
def threeEnd : Ends 4 := ⟨1,1,by decide,by decide,by decide⟩

instance decPairs {d : ℕ} (x : Ends d) (f m : Bool) : DecidablePred (x.pairs f m).cut := by
  intro i
  change Decidable (x.thick f i ∧ m = true ∧ 2*i = x.a+(d-x.c))
  infer_instance
instance decMixed {d : ℕ} (x : Ends d) (f m : Bool) : DecidablePred (x.mixed f m).cut := by
  intro i
  change Decidable ((i = x.a ∧ f = true) ∨ (i = d-x.c ∧ m = true))
  infer_instance
instance decShort (b : Bool) : DecidablePred (shortPair b).cut := by
  intro i
  change Decidable (i = (if b then 1 else 2))
  infer_instance
end Trees32
