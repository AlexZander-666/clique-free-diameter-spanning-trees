import OrderB
import Directions
import ExplicitB
namespace Bridge.Control
open SimpleGraph Count25 Count25.Classify Count25.Layout Count25.Local Orb
def gap : Vec := lengths 1 2
def front : Ends 4 := ⟨1,2,by decide,by decide,by decide⟩

theorem exchanged : ∃ P : Net, Based g253 P ∧ threeFull P ∧
    Nonempty ((build [P] gap).G ≃g (front.flip.mixed false false).G) ∧
    ¬Nonempty ((build [P] gap).G ≃g (front.mixed false false).G) := by
  obtain ⟨P,h,_⟩ := cert_1321_6_g253
  have ok : threeFull P := .inr ⟨g253,List.mem_singleton.mpr rfl,h⟩
  obtain ⟨e⟩ := mixedIso (d := 4) gap rfl (byMap map253 h)
  refine ⟨P,h,ok,⟨e⟩,?_⟩
  rintro ⟨f⟩
  have eq := ((front.flip.mixedIso front (by decide) (by decide) false false false false).mp
    ⟨e.symm.trans f⟩).1
  exact (by decide : front.flip.a ≠ front.a) (congrArg Ends.a eq)

theorem off : IsEmpty (Mark [] (fun _ => false)) :=
  ⟨fun m => Bool.false_ne_true m.property.2⟩

theorem onMark : ∃! e, Marked [] trivial (fun _ => true) ⟨0,le_rfl,rfl⟩ e :=
  mark _ _ _ _

theorem exampleGap :
    Freq.Maximal l1231 4 (TreeDP.graph g153) ∧
    Coords.Added (TreeDP.graph g153) := by
  have m : Freq.Maximal l1231 4 (TreeDP.graph g153) :=
    (Freq.cell1231_4.all _).mpr ⟨g153,by decide,rfl⟩
  apply And.intro m
  refine (Coords.extra_iff m.1.1).mpr ⟨Coords.paired 2 1 (by decide),2,?_⟩
  rw [Coords.decodeList true Freq.ok1231_4_g153]
  apply Prod.ext
  · apply Orb.Matching.Del.ext
    · exact propext (by change (Coords.aa true ∈ _) ↔ False; decide)
    · funext k
      apply propext
      revert k
      simp only [Orb.Matching.complete,Orb.Matching.extra]
      decide
    · funext a k
      apply propext
      revert a k
      simp only [Orb.Matching.complete,Orb.Matching.extra]
      decide
    · funext k
      apply propext
      revert k
      simp only [Orb.Matching.complete,Orb.Matching.extra]
      decide
  · funext a
    apply propext
    revert a
    simp only [Orb.Matching.complete]
    decide
end Bridge.Control
