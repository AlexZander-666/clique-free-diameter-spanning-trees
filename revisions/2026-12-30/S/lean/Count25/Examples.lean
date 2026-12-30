import Count25.Enumerate

/-! # Three independent small-cell representatives -/

namespace Count25.First
open Count25.TreeDP

def intra : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

def separated : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),(3,5),(4,5),(4,6),(5,6)]

def adjacent : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 2000000 in
theorem intra_count : tau (graph intra) = 60 :=
  (eval_correct intra rfl).trans rfl

set_option maxHeartbeats 2000000 in
theorem separated_count : tau (graph separated) = 64 :=
  (eval_correct separated rfl).trans rfl

set_option maxHeartbeats 2000000 in
theorem adjacent_count : tau (graph adjacent) = 100 :=
  (eval_correct adjacent rfl).trans rfl

end Count25.First
