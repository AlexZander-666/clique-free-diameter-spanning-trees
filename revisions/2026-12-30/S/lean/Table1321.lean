import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok1321_4_g187 : Sound l1321 4 full1321 (g187,[(2,3),(4,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,2,0,0,1,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g190 : Sound l1321 4 full1321 (g190,[(1,3),(4,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,2,0,1,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g193 : Sound l1321 4 full1321 (g193,[(1,2),(4,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,2,1,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g147 : Sound l1321 4 full1321 (g147,[(1,2),(1,3),(2,3)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g146 : Sound l1321 4 full1321 (g146,[(1,2),(1,4),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g145 : Sound l1321 4 full1321 (g145,[(1,2),(1,4),(2,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,1,2,0,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g144 : Sound l1321 4 full1321 (g144,[(1,2),(1,5),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,1,2,1,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g143 : Sound l1321 4 full1321 (g143,[(1,2),(1,5),(2,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g195 : Sound l1321 4 full1321 (g195,[(1,2),(3,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,1,1,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g194 : Sound l1321 4 full1321 (g194,[(1,2),(3,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0,0],[0,0,0,1,2,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g142 : Sound l1321 4 full1321 (g142,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,1,0,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g141 : Sound l1321 4 full1321 (g141,[(1,3),(1,4),(3,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,2,1,0,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g140 : Sound l1321 4 full1321 (g140,[(1,3),(1,5),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,2,1,1,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g139 : Sound l1321 4 full1321 (g139,[(1,3),(1,5),(3,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g192 : Sound l1321 4 full1321 (g192,[(1,3),(2,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,1,0,1,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g191 : Sound l1321 4 full1321 (g191,[(1,3),(2,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0,0],[0,0,1,0,2,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g189 : Sound l1321 4 full1321 (g189,[(1,4),(2,3)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,0,1,1,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g188 : Sound l1321 4 full1321 (g188,[(1,5),(2,3)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,0,1,1,2,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g138 : Sound l1321 4 full1321 (g138,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,1,0,0,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g137 : Sound l1321 4 full1321 (g137,[(2,3),(2,4),(3,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,2,0,1,0,1,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g136 : Sound l1321 4 full1321 (g136,[(2,3),(2,5),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,2,0,1,1,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_4_g135 : Sound l1321 4 full1321 (g135,[(2,3),(2,5),(3,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1321_4 : List (Entry 6) := [
  (g187,[(2,3),(4,5)]),
  (g190,[(1,3),(4,5)]),
  (g193,[(1,2),(4,5)]),
  (g147,[(1,2),(1,3),(2,3)]),
  (g146,[(1,2),(1,4),(2,4)]),
  (g145,[(1,2),(1,4),(2,5)]),
  (g144,[(1,2),(1,5),(2,4)]),
  (g143,[(1,2),(1,5),(2,5)]),
  (g195,[(1,2),(3,4)]),
  (g194,[(1,2),(3,5)]),
  (g142,[(1,3),(1,4),(3,4)]),
  (g141,[(1,3),(1,4),(3,5)]),
  (g140,[(1,3),(1,5),(3,4)]),
  (g139,[(1,3),(1,5),(3,5)]),
  (g192,[(1,3),(2,4)]),
  (g191,[(1,3),(2,5)]),
  (g189,[(1,4),(2,3)]),
  (g188,[(1,5),(2,3)]),
  (g138,[(2,3),(2,4),(3,4)]),
  (g137,[(2,3),(2,4),(3,5)]),
  (g136,[(2,3),(2,5),(3,4)]),
  (g135,[(2,3),(2,5),(3,5)])]
theorem quality1321_4 : Quality l1321 4 full1321 cats1321_4 :=
  mkQuality (C := cats1321_4) (cons (p := Sound l1321 4 full1321) ok1321_4_g187 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g190 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g193 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g147 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g146 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g145 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g144 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g143 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g195 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g194 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g142 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g141 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g140 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g139 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g192 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g191 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g189 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g188 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g138 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g137 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g136 (
    cons (p := Sound l1321 4 full1321) ok1321_4_g135 (
    nil)))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1321_4 : Tops l1321 4 (cats1321_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1321_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1321 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have win135 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g135,of_decide_eq_true rfl,(mask hu g135 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩)⟩
    have win136 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g136,of_decide_eq_true rfl,(mask hu g136 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩)⟩
    have win137 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g137,of_decide_eq_true rfl,(mask hu g137 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩)⟩
    have win138 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g138,of_decide_eq_true rfl,(mask hu g138 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩)⟩
    have win139 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g139,of_decide_eq_true rfl,(mask hu g139 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩)⟩
    have win140 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g140,of_decide_eq_true rfl,(mask hu g140 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩)⟩
    have win141 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g141,of_decide_eq_true rfl,(mask hu g141 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩)⟩
    have win142 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g142,of_decide_eq_true rfl,(mask hu g142 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩)⟩
    have win143 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g143,of_decide_eq_true rfl,(mask hu g143 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩)⟩
    have win144 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g144,of_decide_eq_true rfl,(mask hu g144 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩)⟩
    have win145 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g145,of_decide_eq_true rfl,(mask hu g145 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩)⟩
    have win146 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g146,of_decide_eq_true rfl,(mask hu g146 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩)⟩
    have win147 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g147,of_decide_eq_true rfl,(mask hu g147 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩)⟩
    have win187 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g187,of_decide_eq_true rfl,(mask hu g187 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩)⟩
    have win188 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g188,of_decide_eq_true rfl,(mask hu g188 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩)⟩
    have win189 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g189,of_decide_eq_true rfl,(mask hu g189 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩)⟩
    have win190 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g190,of_decide_eq_true rfl,(mask hu g190 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩)⟩
    have win191 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g191,of_decide_eq_true rfl,(mask hu g191 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩)⟩
    have win192 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g192,of_decide_eq_true rfl,(mask hu g192 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩)⟩
    have win193 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g193,of_decide_eq_true rfl,(mask hu g193 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩)⟩
    have win194 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g194,of_decide_eq_true rfl,(mask hu g194 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩)⟩
    have win195 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g195,of_decide_eq_true rfl,(mask hu g195 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩)⟩
    have fork5
        (c7 : (¬G.Adj 2 3) → R)
        (c8 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 2 5) → R)
        (c10 : (¬G.Adj 3 4) → R)
        (c11 : (¬G.Adj 3 5) → R)
        (c12 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [2, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
           Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) : R :=
      fork5
        (fun m7 ↦ win147 m3 m4 m7)
        (fun m8 ↦ win192 m4 m8)
        (fun m9 ↦ win191 m4 m9)
        (fun m10 ↦ win195 m3 m10)
        (fun m11 ↦ win194 m3 m11)
        (fun m12 ↦ win190 m4 m12)
    have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
      fork5
        (fun m7 ↦ win189 m5 m7)
        (fun m8 ↦ win146 m3 m5 m8)
        (fun m9 ↦ win145 m3 m5 m9)
        (fun m10 ↦ win195 m3 m10)
        (fun m11 ↦ win194 m3 m11)
        (fun m12 ↦ win193 m3 m12)
    have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
      fork5
        (fun m7 ↦ win188 m6 m7)
        (fun m8 ↦ win144 m3 m6 m8)
        (fun m9 ↦ win143 m3 m6 m9)
        (fun m10 ↦ win195 m3 m10)
        (fun m11 ↦ win194 m3 m11)
        (fun m12 ↦ win193 m3 m12)
    have fork4
        (c4 : (¬G.Adj 1 3) → R)
        (c5 : (¬G.Adj 1 4) → R)
        (c6 : (¬G.Adj 1 5) → R)
        (c10 : (¬G.Adj 3 4) → R)
        (c11 : (¬G.Adj 3 5) → R)
        (c12 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
           Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split3 (m3 : ¬G.Adj 1 2) : R :=
      fork4
        (fun m4 ↦ split0 m3 m4)
        (fun m5 ↦ split1 m3 m5)
        (fun m6 ↦ split2 m3 m6)
        (fun m10 ↦ win195 m3 m10)
        (fun m11 ↦ win194 m3 m11)
        (fun m12 ↦ win193 m3 m12)
    have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
      fork5
        (fun m7 ↦ win189 m5 m7)
        (fun m8 ↦ win192 m4 m8)
        (fun m9 ↦ win191 m4 m9)
        (fun m10 ↦ win142 m4 m5 m10)
        (fun m11 ↦ win141 m4 m5 m11)
        (fun m12 ↦ win190 m4 m12)
    have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
      fork5
        (fun m7 ↦ win188 m6 m7)
        (fun m8 ↦ win192 m4 m8)
        (fun m9 ↦ win191 m4 m9)
        (fun m10 ↦ win140 m4 m6 m10)
        (fun m11 ↦ win139 m4 m6 m11)
        (fun m12 ↦ win190 m4 m12)
    have fork3
        (c3 : (¬G.Adj 1 2) → R)
        (c5 : (¬G.Adj 1 4) → R)
        (c6 : (¬G.Adj 1 5) → R)
        (c8 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 2 5) → R)
        (c12 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
           Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split6 (m4 : ¬G.Adj 1 3) : R :=
      fork3
        (fun m3 ↦ split0 m3 m4)
        (fun m5 ↦ split4 m4 m5)
        (fun m6 ↦ split5 m4 m6)
        (fun m8 ↦ win192 m4 m8)
        (fun m9 ↦ win191 m4 m9)
        (fun m12 ↦ win190 m4 m12)
    have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
      fork4
        (fun m4 ↦ win147 m3 m4 m7)
        (fun m5 ↦ win189 m5 m7)
        (fun m6 ↦ win188 m6 m7)
        (fun m10 ↦ win195 m3 m10)
        (fun m11 ↦ win194 m3 m11)
        (fun m12 ↦ win187 m7 m12)
    have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
      fork4
        (fun m4 ↦ win192 m4 m8)
        (fun m5 ↦ win189 m5 m7)
        (fun m6 ↦ win188 m6 m7)
        (fun m10 ↦ win138 m7 m8 m10)
        (fun m11 ↦ win137 m7 m8 m11)
        (fun m12 ↦ win187 m7 m12)
    have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
      fork4
        (fun m4 ↦ win191 m4 m9)
        (fun m5 ↦ win189 m5 m7)
        (fun m6 ↦ win188 m6 m7)
        (fun m10 ↦ win136 m7 m9 m10)
        (fun m11 ↦ win135 m7 m9 m11)
        (fun m12 ↦ win187 m7 m12)
    have split10 (m7 : ¬G.Adj 2 3) : R :=
      fork3
        (fun m3 ↦ split7 m3 m7)
        (fun m5 ↦ win189 m5 m7)
        (fun m6 ↦ win188 m6 m7)
        (fun m8 ↦ split8 m7 m8)
        (fun m9 ↦ split9 m7 m9)
        (fun m12 ↦ win187 m7 m12)
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 1 2) → R)
        (c4 : (¬G.Adj 1 3) → R)
        (c7 : (¬G.Adj 2 3) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 1, 2, 3] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
           Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split11 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ split3 m3)
        (fun m4 ↦ split6 m4)
        (fun m7 ↦ split10 m7)
    exact split11
  )
theorem cell1321_4 : Cell l1321 4 576 22 3 cats1321_4 win_1321_4 :=
  finish quality1321_4 tops1321_4 upper_1321_4 values_1321_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1321_5_g232 : Sound l1321 5 full1321 (g232,[(4,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,2,3,0,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g237 : Sound l1321 5 full1321 (g237,[(2,3)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,0,0,2,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g240 : Sound l1321 5 full1321 (g240,[(1,3)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,0,1,0,2,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g241 : Sound l1321 5 full1321 (g241,[(1,2)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,0,0,1,2,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g239 : Sound l1321 5 full1321 (g239,[(1,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,0,1,2,0,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g238 : Sound l1321 5 full1321 (g238,[(1,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,0,1,2,3,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g236 : Sound l1321 5 full1321 (g236,[(2,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,0,2,0,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g235 : Sound l1321 5 full1321 (g235,[(2,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,0,2,3,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g234 : Sound l1321 5 full1321 (g234,[(3,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,2,0,0,3,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1321_5_g233 : Sound l1321 5 full1321 (g233,[(3,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,1,2,0,3,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1321_5 : List (Entry 6) := [
  (g232,[(4,5)]),
  (g237,[(2,3)]),
  (g240,[(1,3)]),
  (g241,[(1,2)]),
  (g239,[(1,4)]),
  (g238,[(1,5)]),
  (g236,[(2,4)]),
  (g235,[(2,5)]),
  (g234,[(3,4)]),
  (g233,[(3,5)])]
theorem quality1321_5 : Quality l1321 5 full1321 cats1321_5 :=
  mkQuality (C := cats1321_5) (cons (p := Sound l1321 5 full1321) ok1321_5_g232 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g237 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g240 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g241 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g239 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g238 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g236 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g235 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g234 (
    cons (p := Sound l1321 5 full1321) ok1321_5_g233 (
    nil)))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1321_5 : Tops l1321 5 (cats1321_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1321_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1321 G h
    have win232 (m12 : ¬G.Adj 4 5) : R :=
      ⟨g232,of_decide_eq_true rfl,(mask hu g232 [(4,5)] rfl ⟨m12,trivial⟩)⟩
    have win233 (m11 : ¬G.Adj 3 5) : R :=
      ⟨g233,of_decide_eq_true rfl,(mask hu g233 [(3,5)] rfl ⟨m11,trivial⟩)⟩
    have win234 (m10 : ¬G.Adj 3 4) : R :=
      ⟨g234,of_decide_eq_true rfl,(mask hu g234 [(3,4)] rfl ⟨m10,trivial⟩)⟩
    have win235 (m9 : ¬G.Adj 2 5) : R :=
      ⟨g235,of_decide_eq_true rfl,(mask hu g235 [(2,5)] rfl ⟨m9,trivial⟩)⟩
    have win236 (m8 : ¬G.Adj 2 4) : R :=
      ⟨g236,of_decide_eq_true rfl,(mask hu g236 [(2,4)] rfl ⟨m8,trivial⟩)⟩
    have win237 (m7 : ¬G.Adj 2 3) : R :=
      ⟨g237,of_decide_eq_true rfl,(mask hu g237 [(2,3)] rfl ⟨m7,trivial⟩)⟩
    have win238 (m6 : ¬G.Adj 1 5) : R :=
      ⟨g238,of_decide_eq_true rfl,(mask hu g238 [(1,5)] rfl ⟨m6,trivial⟩)⟩
    have win239 (m5 : ¬G.Adj 1 4) : R :=
      ⟨g239,of_decide_eq_true rfl,(mask hu g239 [(1,4)] rfl ⟨m5,trivial⟩)⟩
    have win240 (m4 : ¬G.Adj 1 3) : R :=
      ⟨g240,of_decide_eq_true rfl,(mask hu g240 [(1,3)] rfl ⟨m4,trivial⟩)⟩
    have win241 (m3 : ¬G.Adj 1 2) : R :=
      ⟨g241,of_decide_eq_true rfl,(mask hu g241 [(1,2)] rfl ⟨m3,trivial⟩)⟩
    have fork0
        (c3 : (¬G.Adj 1 2) → R)
        (c4 : (¬G.Adj 1 3) → R)
        (c5 : (¬G.Adj 1 4) → R)
        (c6 : (¬G.Adj 1 5) → R)
        (c7 : (¬G.Adj 2 3) → R)
        (c8 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 2 5) → R)
        (c10 : (¬G.Adj 3 4) → R)
        (c11 : (¬G.Adj 3 5) → R)
        (c12 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
           Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m3 ↦ win241 m3)
        (fun m4 ↦ win240 m4)
        (fun m5 ↦ win239 m5)
        (fun m6 ↦ win238 m6)
        (fun m7 ↦ win237 m7)
        (fun m8 ↦ win236 m8)
        (fun m9 ↦ win235 m9)
        (fun m10 ↦ win234 m10)
        (fun m11 ↦ win233 m11)
        (fun m12 ↦ win232 m12)
    exact split0
  )
theorem cell1321_5 : Cell l1321 5 864 10 4 cats1321_5 win_1321_5 :=
  finish quality1321_5 tops1321_5 upper_1321_5 values_1321_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1321_6_g253 : Sound l1321 6 full1321 (g253,[]) :=
  check (fun i j => (([[0,1,2,3,0,0,0],[0,0,1,2,3,4,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1321_6 : List (Entry 6) := [
  (g253,[])]
theorem quality1321_6 : Quality l1321 6 full1321 cats1321_6 :=
  mkQuality (C := cats1321_6) (cons (p := Sound l1321 6 full1321) ok1321_6_g253 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1321_6 (r : ℕ) : Tops l1321 r (cats1321_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats1321_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1321 G h
    have win253 : R :=
      ⟨g253,of_decide_eq_true rfl,(mask hu g253 [] rfl trivial)⟩
    exact win253
  )
theorem cell1321_6 {r : ℕ} (hr : 6 ≤ r) : Cell l1321 r 1296 1 1 cats1321_6 win_1321_6 :=
  finish (relax hr quality1321_6) (tops1321_6 r) (fun G h _ => upper_1321_6 G h) values_1321_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
