import Eliminate
import Select
import Mathlib.Tactic.NormNum
import Count25.Local.C02
open Count25 Count25.TreeDP Count25.Local
namespace Trees32

theorem triangleParallel :
    run (List.finRange 3) 0 ([(0,2),(1,2)] : List (V 2 × V 2))
      (merge Fin.val 0 1) = 2 ∧
    run (List.finRange 3) 0 ([(0,2)] : List (V 2 × V 2))
      (merge Fin.val 0 1) = 1 := by decide

theorem duplicate :
    fresh ([(0,1),(1,0)] : List (V 1 × V 1)) = false ∧
    choose (n := 1) 1 [(0,1),(1,0)] id = 2 ∧
    minor (lap id ([(0,1),(1,0)] : List (V 1 × V 1))) 0 = 2 := by
  rw [cofactor]
  decide

theorem losing :
    rational (lap id g040) 4 = 55 ∧ rational (lap id g042) 0 = 60 := by
  rw [exactQ,exactQ,matrixTree _ g040 rfl, matrixTree _ g042 rfl,g040_count,g042_count]
  norm_num

theorem singular :
    gauss 0 (Matrix.of fun _ _ => 0) = 1 ∧
    gauss 2 (Matrix.of fun i j => if i = j then 0 else 1) = -1 ∧
    gauss 2 (Matrix.of fun _ _ => 0) = 0 := by
  norm_num [gaussDet, Matrix.det_fin_two]
end Trees32
