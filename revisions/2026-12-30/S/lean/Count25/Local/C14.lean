import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 14 -/

namespace Count25.Local
open Count25.TreeDP

def g224 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g224_count : tau (graph g224) = 377 :=
  (eval_correct g224 rfl).trans rfl

def g225 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g225_count : tau (graph g225) = 377 :=
  (eval_correct g225 rfl).trans rfl

def g226 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g226_count : tau (graph g226) = 432 :=
  (eval_correct g226 rfl).trans rfl

def g227 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g227_count : tau (graph g227) = 408 :=
  (eval_correct g227 rfl).trans rfl

def g228 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g228_count : tau (graph g228) = 408 :=
  (eval_correct g228 rfl).trans rfl

def g229 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g229_count : tau (graph g229) = 408 :=
  (eval_correct g229 rfl).trans rfl

def g230 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g230_count : tau (graph g230) = 408 :=
  (eval_correct g230 rfl).trans rfl

def g231 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g231_count : tau (graph g231) = 864 :=
  (eval_correct g231 rfl).trans rfl

def g232 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g232_count : tau (graph g232) = 864 :=
  (eval_correct g232 rfl).trans rfl

def g233 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g233_count : tau (graph g233) = 828 :=
  (eval_correct g233 rfl).trans rfl

def g234 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g234_count : tau (graph g234) = 828 :=
  (eval_correct g234 rfl).trans rfl

def g235 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g235_count : tau (graph g235) = 828 :=
  (eval_correct g235 rfl).trans rfl

def g236 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g236_count : tau (graph g236) = 828 :=
  (eval_correct g236 rfl).trans rfl

def g237 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g237_count : tau (graph g237) = 864 :=
  (eval_correct g237 rfl).trans rfl

def g238 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g238_count : tau (graph g238) = 828 :=
  (eval_correct g238 rfl).trans rfl

def g239 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g239_count : tau (graph g239) = 828 :=
  (eval_correct g239 rfl).trans rfl

end Count25.Local
