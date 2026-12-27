import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 2 -/

namespace Count25.Local
open Count25.TreeDP

def g032 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g032_count : tau (graph g032) = 52 :=
  (eval_correct g032 rfl).trans rfl

def g033 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g033_count : tau (graph g033) = 52 :=
  (eval_correct g033 rfl).trans rfl

def g034 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g034_count : tau (graph g034) = 60 :=
  (eval_correct g034 rfl).trans rfl

def g035 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g035_count : tau (graph g035) = 55 :=
  (eval_correct g035 rfl).trans rfl

def g036 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g036_count : tau (graph g036) = 55 :=
  (eval_correct g036 rfl).trans rfl

def g037 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g037_count : tau (graph g037) = 52 :=
  (eval_correct g037 rfl).trans rfl

def g038 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g038_count : tau (graph g038) = 55 :=
  (eval_correct g038 rfl).trans rfl

def g039 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g039_count : tau (graph g039) = 52 :=
  (eval_correct g039 rfl).trans rfl

def g040 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g040_count : tau (graph g040) = 55 :=
  (eval_correct g040 rfl).trans rfl

def g041 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g041_count : tau (graph g041) = 52 :=
  (eval_correct g041 rfl).trans rfl

def g042 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g042_count : tau (graph g042) = 60 :=
  (eval_correct g042 rfl).trans rfl

def g043 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g043_count : tau (graph g043) = 125 :=
  (eval_correct g043 rfl).trans rfl

def g044 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g044_count : tau (graph g044) = 111 :=
  (eval_correct g044 rfl).trans rfl

def g045 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g045_count : tau (graph g045) = 121 :=
  (eval_correct g045 rfl).trans rfl

def g046 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g046_count : tau (graph g046) = 121 :=
  (eval_correct g046 rfl).trans rfl

def g047 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g047_count : tau (graph g047) = 111 :=
  (eval_correct g047 rfl).trans rfl

end Count25.Local
