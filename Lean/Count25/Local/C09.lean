import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 9 -/

namespace Count25.Local
open Count25.TreeDP

def g144 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g144_count : tau (graph g144) = 308 :=
  (eval_correct g144 rfl).trans rfl

def g145 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g145_count : tau (graph g145) = 308 :=
  (eval_correct g145 rfl).trans rfl

def g146 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g146_count : tau (graph g146) = 288 :=
  (eval_correct g146 rfl).trans rfl

def g147 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g147_count : tau (graph g147) = 324 :=
  (eval_correct g147 rfl).trans rfl

def g148 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g148_count : tau (graph g148) = 324 :=
  (eval_correct g148 rfl).trans rfl

def g149 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g149_count : tau (graph g149) = 288 :=
  (eval_correct g149 rfl).trans rfl

def g150 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g150_count : tau (graph g150) = 288 :=
  (eval_correct g150 rfl).trans rfl

def g151 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g151_count : tau (graph g151) = 288 :=
  (eval_correct g151 rfl).trans rfl

def g152 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g152_count : tau (graph g152) = 320 :=
  (eval_correct g152 rfl).trans rfl

def g153 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g153_count : tau (graph g153) = 281 :=
  (eval_correct g153 rfl).trans rfl

def g154 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g154_count : tau (graph g154) = 281 :=
  (eval_correct g154 rfl).trans rfl

def g155 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g155_count : tau (graph g155) = 308 :=
  (eval_correct g155 rfl).trans rfl

def g156 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g156_count : tau (graph g156) = 288 :=
  (eval_correct g156 rfl).trans rfl

def g157 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g157_count : tau (graph g157) = 281 :=
  (eval_correct g157 rfl).trans rfl

def g158 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g158_count : tau (graph g158) = 288 :=
  (eval_correct g158 rfl).trans rfl

def g159 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g159_count : tau (graph g159) = 281 :=
  (eval_correct g159 rfl).trans rfl

end Count25.Local
