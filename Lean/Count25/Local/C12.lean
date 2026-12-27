import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 12 -/

namespace Count25.Local
open Count25.TreeDP

def g192 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g192_count : tau (graph g192) = 552 :=
  (eval_correct g192 rfl).trans rfl

def g193 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g193_count : tau (graph g193) = 576 :=
  (eval_correct g193 rfl).trans rfl

def g194 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g194_count : tau (graph g194) = 552 :=
  (eval_correct g194 rfl).trans rfl

def g195 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g195_count : tau (graph g195) = 552 :=
  (eval_correct g195 rfl).trans rfl

def g196 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g196_count : tau (graph g196) = 552 :=
  (eval_correct g196 rfl).trans rfl

def g197 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g197_count : tau (graph g197) = 552 :=
  (eval_correct g197 rfl).trans rfl

def g198 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g198_count : tau (graph g198) = 552 :=
  (eval_correct g198 rfl).trans rfl

def g199 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g199_count : tau (graph g199) = 552 :=
  (eval_correct g199 rfl).trans rfl

def g200 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g200_count : tau (graph g200) = 480 :=
  (eval_correct g200 rfl).trans rfl

def g201 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g201_count : tau (graph g201) = 552 :=
  (eval_correct g201 rfl).trans rfl

def g202 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g202_count : tau (graph g202) = 552 :=
  (eval_correct g202 rfl).trans rfl

def g203 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g203_count : tau (graph g203) = 576 :=
  (eval_correct g203 rfl).trans rfl

def g204 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g204_count : tau (graph g204) = 576 :=
  (eval_correct g204 rfl).trans rfl

def g205 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g205_count : tau (graph g205) = 576 :=
  (eval_correct g205 rfl).trans rfl

def g206 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g206_count : tau (graph g206) = 408 :=
  (eval_correct g206 rfl).trans rfl

def g207 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g207_count : tau (graph g207) = 377 :=
  (eval_correct g207 rfl).trans rfl

end Count25.Local
