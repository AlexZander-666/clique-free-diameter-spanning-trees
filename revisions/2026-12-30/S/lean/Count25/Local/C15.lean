import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 15 -/

namespace Count25.Local
open Count25.TreeDP

def g240 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g240_count : tau (graph g240) = 864 :=
  (eval_correct g240 rfl).trans rfl

def g241 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g241_count : tau (graph g241) = 864 :=
  (eval_correct g241 rfl).trans rfl

def g242 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g242_count : tau (graph g242) = 864 :=
  (eval_correct g242 rfl).trans rfl

def g243 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g243_count : tau (graph g243) = 864 :=
  (eval_correct g243 rfl).trans rfl

def g244 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g244_count : tau (graph g244) = 864 :=
  (eval_correct g244 rfl).trans rfl

def g245 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g245_count : tau (graph g245) = 828 :=
  (eval_correct g245 rfl).trans rfl

def g246 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g246_count : tau (graph g246) = 828 :=
  (eval_correct g246 rfl).trans rfl

def g247 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g247_count : tau (graph g247) = 828 :=
  (eval_correct g247 rfl).trans rfl

def g248 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g248_count : tau (graph g248) = 828 :=
  (eval_correct g248 rfl).trans rfl

def g249 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g249_count : tau (graph g249) = 828 :=
  (eval_correct g249 rfl).trans rfl

def g250 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g250_count : tau (graph g250) = 828 :=
  (eval_correct g250 rfl).trans rfl

def g251 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g251_count : tau (graph g251) = 864 :=
  (eval_correct g251 rfl).trans rfl

def g252 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g252_count : tau (graph g252) = 800 :=
  (eval_correct g252 rfl).trans rfl

def g253 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g253_count : tau (graph g253) = 1296 :=
  (eval_correct g253 rfl).trans rfl

def g254 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g254_count : tau (graph g254) = 1296 :=
  (eval_correct g254 rfl).trans rfl

def g255 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 8000000 in
theorem g255_count : tau (graph g255) = 1200 :=
  (eval_correct g255 rfl).trans rfl

end Count25.Local
