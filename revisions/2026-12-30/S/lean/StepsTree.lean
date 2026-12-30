import StepsDist
namespace Steps32
open Trees32 SimpleGraph
variable {n : ℕ}

/-- Exact rational elimination uses the same prepare and Schur entries as
    Trees32.gauss. Each entry is stored before the recursive call. -/
def seekPivot (A : QMat (n+1)) : List (V n) → Job (Option (V n))
  | [] => ⟨none,2⟩
  | i::S => if A i 0 != 0 then ⟨some i,7⟩ else
    let t := seekPivot A S
    ⟨t.val,t.ops+7⟩

theorem pivot_ok (A : QMat (n+1)) (S : List (V n)) :
    (seekPivot A S).val = S.find? (fun i => A i 0 != 0) ∧
    (seekPivot A S).ops ≤ 2+7*S.length := by
  induction S with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i S ih =>
    rw [seekPivot,List.find?_cons,List.length_cons]
    split <;> rename_i h <;> simp [h,ih.1] <;> omega

def fillQ (A : QMat n) (c : ℕ) : Job (QMat n) :=
  let B := tab fun i => tab fun j => (⟨A i j,c⟩ : Job ℚ)
  ⟨Matrix.of B.val,B.ops⟩

theorem fill_le (A : QMat n) (c : ℕ) :
    (fillQ A c).ops ≤ 4+n*(4+n*(c+8)+8) :=
  grid_le n (fun i j => ⟨A i j,c⟩) c (fun _ _ => le_rfl)

def elim : (k : ℕ) → QMat k → Job ℚ
  | 0, _ => ⟨1,3⟩
  | k+1, A =>
    let z := seekPivot A (List.finRange (k+1))
    let b := z.ops+6*(k+1)+6
    match z.val with
    | none => ⟨0,b⟩
    | some i =>
      let B := fillQ (prepare A i) 14
      let C := fillQ (reduceQ B.val) 16
      let t := elim k C.val
      ⟨B.val 0 0 * t.val,b+B.ops+C.ops+t.ops+6⟩

theorem elim_eq (k : ℕ) (A : QMat k) : (elim k A).val = gauss k A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [elim,gauss]
    dsimp only
    rw [(pivot_ok _ _).1]
    split
    next e => rw [e]
    next i e =>
      rw [e]
      exact congrArg (prepare A i 0 0 * ·) (ih (reduceQ (prepare A i)))

theorem elim_le (k : ℕ) (A : QMat k) : (elim k A).ops ≤ 3+140*k^3 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have p := (pivot_ok A (List.finRange _)).2
    rw [List.length_finRange] at p
    rw [elim]
    dsimp only
    split
    · dsimp only
      ring_nf at *
      omega
    next i _ =>
      let B := fillQ (prepare A i) 14
      let C := fillQ (reduceQ B.val) 16
      have b := fill_le (prepare A i) 14
      have c := fill_le (reduceQ B.val) 16
      specialize ih C.val
      change B.ops ≤ _ at b
      change C.ops ≤ _ at c
      change _ + B.ops + C.ops + (elim k C.val).ops + 6 ≤ _
      ring_nf at *
      omega

def degrees (U : Board n Bool) := tab fun i =>
  addUp fun j => (⟨if link U i j then 1 else 0,14⟩ : Job ℕ)

theorem degrees_eq (U : Board n Bool) (i : V n) :
    (degrees U).val i = (graph U).degree i := by
  change (∑ j, if (graph U).Adj i j then (1 : ℕ) else 0) = _
  simp [Finset.sum_boole,degree,neighborFinset_eq_filter]

def minorQ (U : Board n Bool) (d : V n → ℕ) : QMat n :=
  Matrix.of fun i j => if i.succ = j.succ then (d i.succ : ℚ)
    else if link U i.succ j.succ then -1 else 0

theorem minor_eq (U : Board n Bool) :
    minorQ U (degrees U).val =
      ((standard (graph U)).submatrix (0 : V n).succAbove (0 : V n).succAbove).map
        (fun z => (z : ℚ)) := by
  ext i j
  simp only [minorQ,Matrix.of_apply,Matrix.map_apply,Matrix.submatrix_apply,standard,
    Fin.succAbove_zero,degrees_eq]
  change _ = ((if i.succ = j.succ then ((graph U).degree i.succ : ℤ)
    else if link U i.succ j.succ then -1 else 0 : ℤ) : ℚ)
  split <;> simp

def trees (U : Board n Bool) : Job ℚ :=
  seqJ (degrees U) fun z => seqJ (fillQ (minorQ U z) 20) fun A => elim n A

theorem trees_ok (U : Board n Bool) : (trees U).val = (Count25.tau (graph U) : ℚ) := by
  change (elim n (minorQ U (degrees U).val)).val = _
  rw [elim_eq,minor_eq]
  exact rationalGraph (graph U) 0

theorem trees_le (U : Board n Bool) : (trees U).ops ≤ 250*(n+1)^3 := by
  have d := grid_le (n+1) (fun i j => (⟨if link U i j then 1 else 0,14⟩ : Job ℕ))
    14 (fun _ _ => le_rfl)
  change (degrees U).ops ≤ _ at d
  unfold trees
  refine le_trans (seq_le _ _ d
    (fun z => seq_le _ _ (fill_le (minorQ U z) 20) (elim_le n))) ?_
  ring_nf
  omega
end Steps32
