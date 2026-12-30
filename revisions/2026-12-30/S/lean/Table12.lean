import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok12_4_g000 : Sound l12 4 full12 (g000,[]) :=
  check (fun i j => (([[0,1,2],[0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats12_4 : List (Entry 2) := [
  (g000,[])]
theorem quality12_4 : Quality l12 4 full12 cats12_4 :=
  mkQuality (C := cats12_4) (cons (p := Sound l12 4 full12) ok12_4_g000 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops12_4 (r : ℕ) : Tops l12 r (cats12_4.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats12_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_12 G h
    have win0 : R :=
      ⟨g000,of_decide_eq_true rfl,(mask hu g000 [] rfl trivial)⟩
    exact win0
  )
theorem cell12_4 {r : ℕ} (hr : 4 ≤ r) : Cell l12 r 3 1 1 cats12_4 win_12_4 :=
  finish (relax hr quality12_4) (tops12_4 r) (fun G h _ => upper_12_4 G h) values_12_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl


end Bridge.Freq
