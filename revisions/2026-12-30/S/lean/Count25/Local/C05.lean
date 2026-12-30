import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 5 -/

namespace Count25.Local
open Count25.TreeDP

def g080 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g080_count : tau (graph g080) = 216 :=
  (eval_correct g080 rfl).trans rfl

def g081 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g081_count : tau (graph g081) = 224 :=
  (eval_correct g081 rfl).trans rfl

def g082 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g082_count : tau (graph g082) = 224 :=
  (eval_correct g082 rfl).trans rfl

def g083 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g083_count : tau (graph g083) = 216 :=
  (eval_correct g083 rfl).trans rfl

def g084 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g084_count : tau (graph g084) = 224 :=
  (eval_correct g084 rfl).trans rfl

def g085 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g085_count : tau (graph g085) = 224 :=
  (eval_correct g085 rfl).trans rfl

def g086 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g086_count : tau (graph g086) = 180 :=
  (eval_correct g086 rfl).trans rfl

def g087 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g087_count : tau (graph g087) = 180 :=
  (eval_correct g087 rfl).trans rfl

def g088 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g088_count : tau (graph g088) = 180 :=
  (eval_correct g088 rfl).trans rfl

def g089 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g089_count : tau (graph g089) = 185 :=
  (eval_correct g089 rfl).trans rfl

def g090 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g090_count : tau (graph g090) = 185 :=
  (eval_correct g090 rfl).trans rfl

def g091 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g091_count : tau (graph g091) = 185 :=
  (eval_correct g091 rfl).trans rfl

def g092 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g092_count : tau (graph g092) = 185 :=
  (eval_correct g092 rfl).trans rfl

def g093 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g093_count : tau (graph g093) = 185 :=
  (eval_correct g093 rfl).trans rfl

def g094 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g094_count : tau (graph g094) = 185 :=
  (eval_correct g094 rfl).trans rfl

def g095 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g095_count : tau (graph g095) = 200 :=
  (eval_correct g095 rfl).trans rfl

end Count25.Local
