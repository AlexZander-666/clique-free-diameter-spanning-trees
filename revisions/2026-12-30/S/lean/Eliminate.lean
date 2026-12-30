import Standard
import Costs
open Matrix Count25 Count25.Layout SimpleGraph
namespace Trees32
variable {n : ℕ}

abbrev QMat (k : ℕ) := Matrix (Fin k) (Fin k) ℚ

def reduceQ (A : QMat (n+1)) : QMat n :=
  Matrix.of fun i j => A i.succ j.succ + (-(A i.succ 0 / A 0 0)) * A 0 j.succ

theorem eliminate (A : QMat (n+1)) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (reduceQ A).det := by
  let c := fun i => if i = 0 then (0 : ℚ) else -(A i 0 / A 0 0)
  let B : QMat (n+1) := Matrix.of fun i j => A i j + c i * A 0 j
  have e : B.det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  rw [← e, det_succ_column_zero, Finset.sum_eq_single 0]
  · have eq : B.submatrix (0 : Fin (n+1)).succAbove Fin.succ = reduceQ A := by
      ext i j
      simp [B,c,reduceQ]
    rw [eq]
    simp [B,c]
  · intro i _ hi
    have z : B i 0 = 0 := by simp [B,c,hi,neg_mul,div_mul_cancel₀ _ h]
    simp [z]
  · simp

def prepare (A : QMat (n+1)) (i : Fin (n+1)) :=
  if A 0 0 = 0 then A.updateRow 0 (A 0 + A i) else A

theorem prepareOk (A : QMat (n+1)) (i : Fin (n+1)) (h : A i 0 ≠ 0) :
    (prepare A i).det = A.det ∧ prepare A i 0 0 ≠ 0 := by
  unfold prepare
  split
  next e =>
    have ne : (0 : Fin (n+1)) ≠ i := by rintro rfl; contradiction
    exact ⟨det_updateRow_add_self A ne,by simp [updateRow_apply,e,h]⟩
  next e => exact ⟨rfl,e⟩

def gauss : (k : ℕ) → QMat k → ℚ
  | 0, _ => 1
  | k+1, A =>
    match (List.finRange (k+1)).find? (fun i => A i 0 != 0) with
    | none => 0
    | some i =>
      let B := prepare A i
      B 0 0 * gauss k (reduceQ B)

theorem gaussDet (k : ℕ) (A : QMat k) : gauss k A = A.det := by
  induction k with
  | zero => simp [gauss]
  | succ k ih =>
    rw [gauss]
    split
    next e =>
      have z : ∀ i, A i 0 = 0 := by
        simpa using List.find?_eq_none.mp e
      rw [det_succ_column_zero]
      simp [z]
    next i e =>
      have a : A i 0 ≠ 0 := by simpa using List.find?_some e
      obtain ⟨d,p⟩ := prepareOk A i a
      dsimp only
      rw [ih, ← eliminate _ p, d]

def rational (M : Mat n) (r : V n) :=
  gauss n ((M.submatrix r.succAbove r.succAbove).map (fun i => (i : ℚ)))

theorem exactQ (M : Mat n) (r : V n) :
    rational M r = (minor M r : ℚ) := by rw [rational, gaussDet, minor, Int.cast_det]

theorem rationalGraph (G : SimpleGraph (V n)) [DecidableRel G.Adj] (r : V n) :
    rational (standard G) r = (tau G : ℚ) := by
  rw [exactQ,allGraphs]
  simp

open SimpleGraph in
theorem whole (L : List Net) (x : Vec) (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (e : G ≃g (build L x).G) (r : V n) :
    rational (standard G) r = (weight L : ℚ) := by rw [rationalGraph, tau_iso e, build_weight]


noncomputable def numbering (A : Net) : V (Nat.card A.V - 1) ≃ A.V := by
  letI := Fintype.ofFinite A.V
  have h := Fintype.card_pos_iff.mpr (show Nonempty A.V from ⟨A.o⟩)
  exact (Fintype.equivFinOfCardEq (α := A.V) (by rw [Nat.card_eq_fintype_card]; omega)).symm

open scoped Classical in
noncomputable def byMinor (A : Net) : ℕ :=
  (rational (standard (A.G.comap (numbering A))) 0).num.toNat

theorem byMinor_eq (A : Net) : byMinor A = tau A.G := by
  unfold byMinor
  rw [rationalGraph,tau_iso (Iso.comap (numbering A) A.G)]
  simp

theorem anyBuild (L : List Net) (x : Vec) : byMinor (build L x) = weight L := by
  rw [byMinor_eq,build_weight]

open scoped Classical in
theorem poolScore (w d r : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) (x : Rule.Code w → Vec) :
    let t := fun Z : Rule.Code w => byMinor (build Z.1 (x Z))
    let s := G32Algo.scorePass t (Rule.pool w d r).toList
    s.b = Rule.best w d r ∧ s.count = (Rule.pool w d r).card ∧ s.ties = Rule.answers w d r := by
  have e : (fun Z : Rule.Code w => byMinor (build Z.1 (x Z))) =
      (fun Z => weight Z.1) := funext fun _ => anyBuild _ _
  rw [e]
  exact G32Algo.globalPass w d r hd hr
end Trees32
