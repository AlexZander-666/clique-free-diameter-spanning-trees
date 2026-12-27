import Count25.Cover
import Count25.Local.C00

/-! # Exact upper bound and equality for the levels (1, 2, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l121 : Fin 4 → ℕ := fun i ↦ ([0, 1, 1, 2] : List ℕ).get i

def full121 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3)]

set_option maxHeartbeats 4000000 in
theorem band_121 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l121) :
    G ≤ graph full121 := band h _ (of_decide_eq_true rfl)

def win_121_4 : List (List (Fin 4 × Fin 4)) := [g004]

set_option maxHeartbeats 4000000 in
theorem upper_121_4 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l121) :
    Bound G 8 (Winners win_121_4) :=
  let R := Bound G 8 (Winners win_121_4)
  have hu := band_121 G h
  have win4 : R :=
    tie (mask hu g004 [] rfl trivial)
      g004_count (of_decide_eq_true rfl) ⟨g004, of_decide_eq_true rfl, rfl⟩
  win4

theorem values_121_4 : AllCount 8 win_121_4 :=
  ⟨g004_count, trivial⟩

end Count25.Local
