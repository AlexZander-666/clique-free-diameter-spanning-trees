import Count25.Enumerate

/-! # Kernel evaluation of labelled local tree counts, part 0 -/

namespace Count25.Local
open Count25.TreeDP

def g000 : List (Fin 3 × Fin 3) :=
  [(0,1),(0,2),(1,2)]

set_option maxHeartbeats 8000000 in
theorem g000_count : tau (graph g000) = 3 :=
  (eval_correct g000 rfl).trans rfl

def g001 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3)]

set_option maxHeartbeats 8000000 in
theorem g001_count : tau (graph g001) = 8 :=
  (eval_correct g001 rfl).trans rfl

def g002 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(2,3)]

set_option maxHeartbeats 8000000 in
theorem g002_count : tau (graph g002) = 8 :=
  (eval_correct g002 rfl).trans rfl

def g003 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,3),(2,3)]

set_option maxHeartbeats 8000000 in
theorem g003_count : tau (graph g003) = 8 :=
  (eval_correct g003 rfl).trans rfl

def g004 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3)]

set_option maxHeartbeats 8000000 in
theorem g004_count : tau (graph g004) = 8 :=
  (eval_correct g004 rfl).trans rfl

def g005 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

set_option maxHeartbeats 8000000 in
theorem g005_count : tau (graph g005) = 16 :=
  (eval_correct g005 rfl).trans rfl

def g006 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]

set_option maxHeartbeats 8000000 in
theorem g006_count : tau (graph g006) = 20 :=
  (eval_correct g006 rfl).trans rfl

def g007 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(2,4)]

set_option maxHeartbeats 8000000 in
theorem g007_count : tau (graph g007) = 20 :=
  (eval_correct g007 rfl).trans rfl

def g008 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(2,3),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g008_count : tau (graph g008) = 20 :=
  (eval_correct g008 rfl).trans rfl

def g009 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g009_count : tau (graph g009) = 20 :=
  (eval_correct g009 rfl).trans rfl

def g010 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4)]

set_option maxHeartbeats 8000000 in
theorem g010_count : tau (graph g010) = 20 :=
  (eval_correct g010 rfl).trans rfl

def g011 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g011_count : tau (graph g011) = 21 :=
  (eval_correct g011 rfl).trans rfl

def g012 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g012_count : tau (graph g012) = 21 :=
  (eval_correct g012 rfl).trans rfl

def g013 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g013_count : tau (graph g013) = 21 :=
  (eval_correct g013 rfl).trans rfl

def g014 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g014_count : tau (graph g014) = 21 :=
  (eval_correct g014 rfl).trans rfl

def g015 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 8000000 in
theorem g015_count : tau (graph g015) = 24 :=
  (eval_correct g015 rfl).trans rfl

end Count25.Local
