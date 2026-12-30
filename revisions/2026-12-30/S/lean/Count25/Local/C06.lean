import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 6 -/

namespace Count25.Local
open Count25.TreeDP

def g096 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g096_count : tau (graph g096) = 136 :=
  (eval_correct g096 rfl).trans rfl

def g097 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g097_count : tau (graph g097) = 144 :=
  (eval_correct g097 rfl).trans rfl

def g098 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g098_count : tau (graph g098) = 144 :=
  (eval_correct g098 rfl).trans rfl

def g099 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g099_count : tau (graph g099) = 144 :=
  (eval_correct g099 rfl).trans rfl

def g100 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g100_count : tau (graph g100) = 144 :=
  (eval_correct g100 rfl).trans rfl

def g101 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g101_count : tau (graph g101) = 136 :=
  (eval_correct g101 rfl).trans rfl

def g102 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g102_count : tau (graph g102) = 144 :=
  (eval_correct g102 rfl).trans rfl

def g103 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g103_count : tau (graph g103) = 144 :=
  (eval_correct g103 rfl).trans rfl

def g104 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g104_count : tau (graph g104) = 144 :=
  (eval_correct g104 rfl).trans rfl

def g105 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g105_count : tau (graph g105) = 144 :=
  (eval_correct g105 rfl).trans rfl

def g106 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g106_count : tau (graph g106) = 136 :=
  (eval_correct g106 rfl).trans rfl

def g107 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g107_count : tau (graph g107) = 144 :=
  (eval_correct g107 rfl).trans rfl

def g108 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g108_count : tau (graph g108) = 144 :=
  (eval_correct g108 rfl).trans rfl

def g109 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g109_count : tau (graph g109) = 144 :=
  (eval_correct g109 rfl).trans rfl

def g110 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g110_count : tau (graph g110) = 144 :=
  (eval_correct g110 rfl).trans rfl

def g111 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g111_count : tau (graph g111) = 136 :=
  (eval_correct g111 rfl).trans rfl

end Count25.Local
