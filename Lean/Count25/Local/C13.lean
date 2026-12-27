import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 13 -/

namespace Count25.Local
open Count25.TreeDP

def g208 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g208_count : tau (graph g208) = 377 :=
  (eval_correct g208 rfl).trans rfl

def g209 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g209_count : tau (graph g209) = 377 :=
  (eval_correct g209 rfl).trans rfl

def g210 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g210_count : tau (graph g210) = 377 :=
  (eval_correct g210 rfl).trans rfl

def g211 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g211_count : tau (graph g211) = 408 :=
  (eval_correct g211 rfl).trans rfl

def g212 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g212_count : tau (graph g212) = 377 :=
  (eval_correct g212 rfl).trans rfl

def g213 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g213_count : tau (graph g213) = 377 :=
  (eval_correct g213 rfl).trans rfl

def g214 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g214_count : tau (graph g214) = 377 :=
  (eval_correct g214 rfl).trans rfl

def g215 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g215_count : tau (graph g215) = 377 :=
  (eval_correct g215 rfl).trans rfl

def g216 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g216_count : tau (graph g216) = 408 :=
  (eval_correct g216 rfl).trans rfl

def g217 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g217_count : tau (graph g217) = 377 :=
  (eval_correct g217 rfl).trans rfl

def g218 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g218_count : tau (graph g218) = 377 :=
  (eval_correct g218 rfl).trans rfl

def g219 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g219_count : tau (graph g219) = 377 :=
  (eval_correct g219 rfl).trans rfl

def g220 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g220_count : tau (graph g220) = 377 :=
  (eval_correct g220 rfl).trans rfl

def g221 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g221_count : tau (graph g221) = 408 :=
  (eval_correct g221 rfl).trans rfl

def g222 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g222_count : tau (graph g222) = 377 :=
  (eval_correct g222 rfl).trans rfl

def g223 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g223_count : tau (graph g223) = 377 :=
  (eval_correct g223 rfl).trans rfl

end Count25.Local
