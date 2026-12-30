import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 1 -/

namespace Count25.Local
open Count25.TreeDP

def g016 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g016_count : tau (graph g016) = 45 :=
  (eval_correct g016 rfl).trans rfl

def g017 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g017_count : tau (graph g017) = 45 :=
  (eval_correct g017 rfl).trans rfl

def g018 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)]

set_option maxHeartbeats 8000000 in
theorem g018_count : tau (graph g018) = 45 :=
  (eval_correct g018 rfl).trans rfl

def g019 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g019_count : tau (graph g019) = 45 :=
  (eval_correct g019 rfl).trans rfl

def g020 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g020_count : tau (graph g020) = 45 :=
  (eval_correct g020 rfl).trans rfl

def g021 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g021_count : tau (graph g021) = 45 :=
  (eval_correct g021 rfl).trans rfl

def g022 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g022_count : tau (graph g022) = 40 :=
  (eval_correct g022 rfl).trans rfl

def g023 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]

set_option maxHeartbeats 8000000 in
theorem g023_count : tau (graph g023) = 75 :=
  (eval_correct g023 rfl).trans rfl

def g024 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g024_count : tau (graph g024) = 75 :=
  (eval_correct g024 rfl).trans rfl

def g025 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g025_count : tau (graph g025) = 75 :=
  (eval_correct g025 rfl).trans rfl

def g026 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g026_count : tau (graph g026) = 75 :=
  (eval_correct g026 rfl).trans rfl

def g027 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g027_count : tau (graph g027) = 75 :=
  (eval_correct g027 rfl).trans rfl

def g028 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g028_count : tau (graph g028) = 75 :=
  (eval_correct g028 rfl).trans rfl

def g029 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g029_count : tau (graph g029) = 75 :=
  (eval_correct g029 rfl).trans rfl

def g030 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]

set_option maxHeartbeats 8000000 in
theorem g030_count : tau (graph g030) = 48 :=
  (eval_correct g030 rfl).trans rfl

def g031 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g031_count : tau (graph g031) = 52 :=
  (eval_correct g031 rfl).trans rfl

end Count25.Local
