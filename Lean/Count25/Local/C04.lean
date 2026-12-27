import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 4 -/

namespace Count25.Local
open Count25.TreeDP

def g064 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g064_count : tau (graph g064) = 111 :=
  (eval_correct g064 rfl).trans rfl

def g065 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g065_count : tau (graph g065) = 114 :=
  (eval_correct g065 rfl).trans rfl

def g066 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g066_count : tau (graph g066) = 114 :=
  (eval_correct g066 rfl).trans rfl

def g067 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g067_count : tau (graph g067) = 111 :=
  (eval_correct g067 rfl).trans rfl

def g068 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g068_count : tau (graph g068) = 114 :=
  (eval_correct g068 rfl).trans rfl

def g069 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g069_count : tau (graph g069) = 114 :=
  (eval_correct g069 rfl).trans rfl

def g070 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g070_count : tau (graph g070) = 120 :=
  (eval_correct g070 rfl).trans rfl

def g071 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g071_count : tau (graph g071) = 120 :=
  (eval_correct g071 rfl).trans rfl

def g072 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g072_count : tau (graph g072) = 120 :=
  (eval_correct g072 rfl).trans rfl

def g073 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g073_count : tau (graph g073) = 216 :=
  (eval_correct g073 rfl).trans rfl

def g074 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g074_count : tau (graph g074) = 216 :=
  (eval_correct g074 rfl).trans rfl

def g075 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g075_count : tau (graph g075) = 216 :=
  (eval_correct g075 rfl).trans rfl

def g076 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g076_count : tau (graph g076) = 216 :=
  (eval_correct g076 rfl).trans rfl

def g077 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]

set_option maxHeartbeats 8000000 in
theorem g077_count : tau (graph g077) = 216 :=
  (eval_correct g077 rfl).trans rfl

def g078 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g078_count : tau (graph g078) = 224 :=
  (eval_correct g078 rfl).trans rfl

def g079 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 8000000 in
theorem g079_count : tau (graph g079) = 224 :=
  (eval_correct g079 rfl).trans rfl

end Count25.Local
