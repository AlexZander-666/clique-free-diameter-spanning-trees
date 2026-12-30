import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 11 -/

namespace Count25.Local
open Count25.TreeDP

def g176 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g176_count : tau (graph g176) = 281 :=
  (eval_correct g176 rfl).trans rfl

def g177 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g177_count : tau (graph g177) = 308 :=
  (eval_correct g177 rfl).trans rfl

def g178 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(2,5),(3,4),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g178_count : tau (graph g178) = 288 :=
  (eval_correct g178 rfl).trans rfl

def g179 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g179_count : tau (graph g179) = 288 :=
  (eval_correct g179 rfl).trans rfl

def g180 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g180_count : tau (graph g180) = 576 :=
  (eval_correct g180 rfl).trans rfl

def g181 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g181_count : tau (graph g181) = 576 :=
  (eval_correct g181 rfl).trans rfl

def g182 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g182_count : tau (graph g182) = 576 :=
  (eval_correct g182 rfl).trans rfl

def g183 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g183_count : tau (graph g183) = 576 :=
  (eval_correct g183 rfl).trans rfl

def g184 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g184_count : tau (graph g184) = 576 :=
  (eval_correct g184 rfl).trans rfl

def g185 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g185_count : tau (graph g185) = 576 :=
  (eval_correct g185 rfl).trans rfl

def g186 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g186_count : tau (graph g186) = 540 :=
  (eval_correct g186 rfl).trans rfl

def g187 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g187_count : tau (graph g187) = 576 :=
  (eval_correct g187 rfl).trans rfl

def g188 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g188_count : tau (graph g188) = 552 :=
  (eval_correct g188 rfl).trans rfl

def g189 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g189_count : tau (graph g189) = 552 :=
  (eval_correct g189 rfl).trans rfl

def g190 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g190_count : tau (graph g190) = 576 :=
  (eval_correct g190 rfl).trans rfl

def g191 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 8000000 in
theorem g191_count : tau (graph g191) = 552 :=
  (eval_correct g191 rfl).trans rfl

end Count25.Local
