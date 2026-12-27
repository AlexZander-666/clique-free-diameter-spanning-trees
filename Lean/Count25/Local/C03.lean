import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 3 -/

namespace Count25.Local
open Count25.TreeDP

def g048 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g048_count : tau (graph g048) = 111 :=
  (eval_correct g048 rfl).trans rfl

def g049 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g049_count : tau (graph g049) = 121 :=
  (eval_correct g049 rfl).trans rfl

def g050 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g050_count : tau (graph g050) = 121 :=
  (eval_correct g050 rfl).trans rfl

def g051 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g051_count : tau (graph g051) = 111 :=
  (eval_correct g051 rfl).trans rfl

def g052 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g052_count : tau (graph g052) = 111 :=
  (eval_correct g052 rfl).trans rfl

def g053 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g053_count : tau (graph g053) = 121 :=
  (eval_correct g053 rfl).trans rfl

def g054 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g054_count : tau (graph g054) = 121 :=
  (eval_correct g054 rfl).trans rfl

def g055 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g055_count : tau (graph g055) = 111 :=
  (eval_correct g055 rfl).trans rfl

def g056 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g056_count : tau (graph g056) = 135 :=
  (eval_correct g056 rfl).trans rfl

def g057 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g057_count : tau (graph g057) = 111 :=
  (eval_correct g057 rfl).trans rfl

def g058 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g058_count : tau (graph g058) = 111 :=
  (eval_correct g058 rfl).trans rfl

def g059 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g059_count : tau (graph g059) = 111 :=
  (eval_correct g059 rfl).trans rfl

def g060 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g060_count : tau (graph g060) = 111 :=
  (eval_correct g060 rfl).trans rfl

def g061 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g061_count : tau (graph g061) = 100 :=
  (eval_correct g061 rfl).trans rfl

def g062 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g062_count : tau (graph g062) = 114 :=
  (eval_correct g062 rfl).trans rfl

def g063 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g063_count : tau (graph g063) = 114 :=
  (eval_correct g063 rfl).trans rfl

end Count25.Local
