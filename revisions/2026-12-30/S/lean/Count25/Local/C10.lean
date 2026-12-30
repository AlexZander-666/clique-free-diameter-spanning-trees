import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 10 -/

namespace Count25.Local
open Count25.TreeDP

def g160 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g160_count : tau (graph g160) = 308 :=
  (eval_correct g160 rfl).trans rfl

def g161 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g161_count : tau (graph g161) = 281 :=
  (eval_correct g161 rfl).trans rfl

def g162 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g162_count : tau (graph g162) = 281 :=
  (eval_correct g162 rfl).trans rfl

def g163 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g163_count : tau (graph g163) = 308 :=
  (eval_correct g163 rfl).trans rfl

def g164 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g164_count : tau (graph g164) = 288 :=
  (eval_correct g164 rfl).trans rfl

def g165 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g165_count : tau (graph g165) = 288 :=
  (eval_correct g165 rfl).trans rfl

def g166 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g166_count : tau (graph g166) = 281 :=
  (eval_correct g166 rfl).trans rfl

def g167 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g167_count : tau (graph g167) = 281 :=
  (eval_correct g167 rfl).trans rfl

def g168 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g168_count : tau (graph g168) = 308 :=
  (eval_correct g168 rfl).trans rfl

def g169 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g169_count : tau (graph g169) = 288 :=
  (eval_correct g169 rfl).trans rfl

def g170 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g170_count : tau (graph g170) = 281 :=
  (eval_correct g170 rfl).trans rfl

def g171 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g171_count : tau (graph g171) = 288 :=
  (eval_correct g171 rfl).trans rfl

def g172 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g172_count : tau (graph g172) = 281 :=
  (eval_correct g172 rfl).trans rfl

def g173 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g173_count : tau (graph g173) = 308 :=
  (eval_correct g173 rfl).trans rfl

def g174 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6)]

set_option maxHeartbeats 8000000 in
theorem g174_count : tau (graph g174) = 288 :=
  (eval_correct g174 rfl).trans rfl

def g175 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(3,6),(4,5),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g175_count : tau (graph g175) = 281 :=
  (eval_correct g175 rfl).trans rfl

end Count25.Local
