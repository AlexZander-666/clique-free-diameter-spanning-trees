import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok121_4_g004 : Sound l121 4 full121 (g004,[]) :=
  check (fun i j => (([[0,1,2,0],[0,0,1,2],[0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats121_4 : List (Entry 3) := [
  (g004,[])]
theorem quality121_4 : Quality l121 4 full121 cats121_4 :=
  mkQuality (C := cats121_4) (cons (p := Sound l121 4 full121) ok121_4_g004 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops121_4 (r : ℕ) : Tops l121 r (cats121_4.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats121_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_121 G h
    have win4 : R :=
      ⟨g004,of_decide_eq_true rfl,(mask hu g004 [] rfl trivial)⟩
    exact win4
  )
theorem cell121_4 {r : ℕ} (hr : 4 ≤ r) : Cell l121 r 8 1 1 cats121_4 win_121_4 :=
  finish (relax hr quality121_4) (tops121_4 r) (fun G h _ => upper_121_4 G h) values_121_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl


end Bridge.Freq
