import Count25.Cover
import Count25.Local.C00

/-! # Exact upper bound and equality for the levels (1, 2) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l12 : Fin 3 → ℕ := fun i ↦ ([0, 1, 1] : List ℕ).get i

def full12 : List (Fin 3 × Fin 3) :=
  [(0,1),(0,2),(1,2)]

set_option maxHeartbeats 4000000 in
theorem band_12 (G : SimpleGraph (Fin 3)) (h : Layered G 0 l12) :
    G ≤ graph full12 := band h _ (of_decide_eq_true rfl)

def win_12_4 : List (List (Fin 3 × Fin 3)) := [g000]

set_option maxHeartbeats 4000000 in
theorem upper_12_4 (G : SimpleGraph (Fin 3)) (h : Layered G 0 l12) :
    Bound G 3 (Winners win_12_4) :=
  let R := Bound G 3 (Winners win_12_4)
  have hu := band_12 G h
  have win0 : R :=
    tie (mask hu g000 [] rfl trivial)
      g000_count (of_decide_eq_true rfl) ⟨g000, of_decide_eq_true rfl, rfl⟩
  win0

theorem values_12_4 : AllCount 3 win_12_4 :=
  ⟨g000_count, trivial⟩

end Count25.Local
