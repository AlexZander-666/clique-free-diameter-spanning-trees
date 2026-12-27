import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 8 -/

namespace Count25.Local
open Count25.TreeDP

def g128 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g128_count : tau (graph g128) = 336 :=
  (eval_correct g128 rfl).trans rfl

def g129 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g129_count : tau (graph g129) = 360 :=
  (eval_correct g129 rfl).trans rfl

def g130 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g130_count : tau (graph g130) = 336 :=
  (eval_correct g130 rfl).trans rfl

def g131 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g131_count : tau (graph g131) = 336 :=
  (eval_correct g131 rfl).trans rfl

def g132 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g132_count : tau (graph g132) = 360 :=
  (eval_correct g132 rfl).trans rfl

def g133 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g133_count : tau (graph g133) = 360 :=
  (eval_correct g133 rfl).trans rfl

def g134 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g134_count : tau (graph g134) = 300 :=
  (eval_correct g134 rfl).trans rfl

def g135 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g135_count : tau (graph g135) = 288 :=
  (eval_correct g135 rfl).trans rfl

def g136 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g136_count : tau (graph g136) = 308 :=
  (eval_correct g136 rfl).trans rfl

def g137 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,5),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g137_count : tau (graph g137) = 308 :=
  (eval_correct g137 rfl).trans rfl

def g138 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g138_count : tau (graph g138) = 288 :=
  (eval_correct g138 rfl).trans rfl

def g139 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(2,5),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g139_count : tau (graph g139) = 288 :=
  (eval_correct g139 rfl).trans rfl

def g140 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(2,5),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g140_count : tau (graph g140) = 308 :=
  (eval_correct g140 rfl).trans rfl

def g141 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g141_count : tau (graph g141) = 308 :=
  (eval_correct g141 rfl).trans rfl

def g142 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g142_count : tau (graph g142) = 288 :=
  (eval_correct g142 rfl).trans rfl

def g143 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g143_count : tau (graph g143) = 288 :=
  (eval_correct g143 rfl).trans rfl

end Count25.Local
