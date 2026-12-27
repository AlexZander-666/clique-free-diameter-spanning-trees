import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 7 -/

namespace Count25.Local
open Count25.TreeDP

def g112 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g112_count : tau (graph g112) = 144 :=
  (eval_correct g112 rfl).trans rfl

def g113 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g113_count : tau (graph g113) = 144 :=
  (eval_correct g113 rfl).trans rfl

def g114 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g114_count : tau (graph g114) = 144 :=
  (eval_correct g114 rfl).trans rfl

def g115 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g115_count : tau (graph g115) = 144 :=
  (eval_correct g115 rfl).trans rfl

def g116 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g116_count : tau (graph g116) = 144 :=
  (eval_correct g116 rfl).trans rfl

def g117 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g117_count : tau (graph g117) = 156 :=
  (eval_correct g117 rfl).trans rfl

def g118 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g118_count : tau (graph g118) = 156 :=
  (eval_correct g118 rfl).trans rfl

def g119 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g119_count : tau (graph g119) = 156 :=
  (eval_correct g119 rfl).trans rfl

def g120 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g120_count : tau (graph g120) = 156 :=
  (eval_correct g120 rfl).trans rfl

def g121 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g121_count : tau (graph g121) = 384 :=
  (eval_correct g121 rfl).trans rfl

def g122 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g122_count : tau (graph g122) = 384 :=
  (eval_correct g122 rfl).trans rfl

def g123 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g123_count : tau (graph g123) = 384 :=
  (eval_correct g123 rfl).trans rfl

def g124 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g124_count : tau (graph g124) = 324 :=
  (eval_correct g124 rfl).trans rfl

def g125 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g125_count : tau (graph g125) = 336 :=
  (eval_correct g125 rfl).trans rfl

def g126 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g126_count : tau (graph g126) = 336 :=
  (eval_correct g126 rfl).trans rfl

def g127 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g127_count : tau (graph g127) = 336 :=
  (eval_correct g127 rfl).trans rfl

end Count25.Local
