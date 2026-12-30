import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok132_4_g078 : Sound l132 4 full132 (g078,[(1,5),(2,3)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,0,1,1,2,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g079 : Sound l132 4 full132 (g079,[(1,4),(2,3)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,0,1,1,0,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g081 : Sound l132 4 full132 (g081,[(1,3),(2,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,1,0,2,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g082 : Sound l132 4 full132 (g082,[(1,3),(2,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,1,0,1,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g084 : Sound l132 4 full132 (g084,[(1,2),(3,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,1,2,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g085 : Sound l132 4 full132 (g085,[(1,2),(3,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,1,1,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g056 : Sound l132 4 full132 (g056,[(1,2),(1,3),(2,3)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,0,1,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g055 : Sound l132 4 full132 (g055,[(1,2),(1,4),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,1,0,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g054 : Sound l132 4 full132 (g054,[(1,2),(1,4),(2,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,1,2,0,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g053 : Sound l132 4 full132 (g053,[(1,2),(1,5),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,1,2,1,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g052 : Sound l132 4 full132 (g052,[(1,2),(1,5),(2,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,1,2,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g083 : Sound l132 4 full132 (g083,[(1,2),(4,5)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,2,1,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g051 : Sound l132 4 full132 (g051,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,1,0,0,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g050 : Sound l132 4 full132 (g050,[(1,3),(1,4),(3,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,2,1,0,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g049 : Sound l132 4 full132 (g049,[(1,3),(1,5),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,2,1,1,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g048 : Sound l132 4 full132 (g048,[(1,3),(1,5),(3,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,1,0,2,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g080 : Sound l132 4 full132 (g080,[(1,3),(4,5)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,2,0,1,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g047 : Sound l132 4 full132 (g047,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,1,0,0,0,2],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g046 : Sound l132 4 full132 (g046,[(2,3),(2,4),(3,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,2,0,1,0,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g045 : Sound l132 4 full132 (g045,[(2,3),(2,5),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,2,0,1,1,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g044 : Sound l132 4 full132 (g044,[(2,3),(2,5),(3,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,1,0,0,2,0],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_4_g077 : Sound l132 4 full132 (g077,[(2,3),(4,5)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,2,0,0,1,1],[0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats132_4 : List (Entry 5) := [
  (g078,[(1,5),(2,3)]),
  (g079,[(1,4),(2,3)]),
  (g081,[(1,3),(2,5)]),
  (g082,[(1,3),(2,4)]),
  (g084,[(1,2),(3,5)]),
  (g085,[(1,2),(3,4)]),
  (g056,[(1,2),(1,3),(2,3)]),
  (g055,[(1,2),(1,4),(2,4)]),
  (g054,[(1,2),(1,4),(2,5)]),
  (g053,[(1,2),(1,5),(2,4)]),
  (g052,[(1,2),(1,5),(2,5)]),
  (g083,[(1,2),(4,5)]),
  (g051,[(1,3),(1,4),(3,4)]),
  (g050,[(1,3),(1,4),(3,5)]),
  (g049,[(1,3),(1,5),(3,4)]),
  (g048,[(1,3),(1,5),(3,5)]),
  (g080,[(1,3),(4,5)]),
  (g047,[(2,3),(2,4),(3,4)]),
  (g046,[(2,3),(2,4),(3,5)]),
  (g045,[(2,3),(2,5),(3,4)]),
  (g044,[(2,3),(2,5),(3,5)]),
  (g077,[(2,3),(4,5)])]
theorem quality132_4 : Quality l132 4 full132 cats132_4 :=
  mkQuality (C := cats132_4) (cons (p := Sound l132 4 full132) ok132_4_g078 (
    cons (p := Sound l132 4 full132) ok132_4_g079 (
    cons (p := Sound l132 4 full132) ok132_4_g081 (
    cons (p := Sound l132 4 full132) ok132_4_g082 (
    cons (p := Sound l132 4 full132) ok132_4_g084 (
    cons (p := Sound l132 4 full132) ok132_4_g085 (
    cons (p := Sound l132 4 full132) ok132_4_g056 (
    cons (p := Sound l132 4 full132) ok132_4_g055 (
    cons (p := Sound l132 4 full132) ok132_4_g054 (
    cons (p := Sound l132 4 full132) ok132_4_g053 (
    cons (p := Sound l132 4 full132) ok132_4_g052 (
    cons (p := Sound l132 4 full132) ok132_4_g083 (
    cons (p := Sound l132 4 full132) ok132_4_g051 (
    cons (p := Sound l132 4 full132) ok132_4_g050 (
    cons (p := Sound l132 4 full132) ok132_4_g049 (
    cons (p := Sound l132 4 full132) ok132_4_g048 (
    cons (p := Sound l132 4 full132) ok132_4_g080 (
    cons (p := Sound l132 4 full132) ok132_4_g047 (
    cons (p := Sound l132 4 full132) ok132_4_g046 (
    cons (p := Sound l132 4 full132) ok132_4_g045 (
    cons (p := Sound l132 4 full132) ok132_4_g044 (
    cons (p := Sound l132 4 full132) ok132_4_g077 (
    nil)))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops132_4 : Tops l132 4 (cats132_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats132_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_132 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have win44 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g044,of_decide_eq_true rfl,(mask hu g044 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩)⟩
    have win45 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g045,of_decide_eq_true rfl,(mask hu g045 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩)⟩
    have win46 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g046,of_decide_eq_true rfl,(mask hu g046 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩)⟩
    have win47 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g047,of_decide_eq_true rfl,(mask hu g047 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩)⟩
    have win48 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g048,of_decide_eq_true rfl,(mask hu g048 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩)⟩
    have win49 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g049,of_decide_eq_true rfl,(mask hu g049 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩)⟩
    have win50 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g050,of_decide_eq_true rfl,(mask hu g050 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩)⟩
    have win51 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g051,of_decide_eq_true rfl,(mask hu g051 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩)⟩
    have win52 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g052,of_decide_eq_true rfl,(mask hu g052 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩)⟩
    have win53 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g053,of_decide_eq_true rfl,(mask hu g053 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩)⟩
    have win54 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g054,of_decide_eq_true rfl,(mask hu g054 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩)⟩
    have win55 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g055,of_decide_eq_true rfl,(mask hu g055 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩)⟩
    have win56 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g056,of_decide_eq_true rfl,(mask hu g056 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩)⟩
    have win77 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g077,of_decide_eq_true rfl,(mask hu g077 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩)⟩
    have win78 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g078,of_decide_eq_true rfl,(mask hu g078 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩)⟩
    have win79 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g079,of_decide_eq_true rfl,(mask hu g079 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩)⟩
    have win80 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g080,of_decide_eq_true rfl,(mask hu g080 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩)⟩
    have win81 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
      ⟨g081,of_decide_eq_true rfl,(mask hu g081 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩)⟩
    have win82 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g082,of_decide_eq_true rfl,(mask hu g082 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩)⟩
    have win83 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g083,of_decide_eq_true rfl,(mask hu g083 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩)⟩
    have win84 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
      ⟨g084,of_decide_eq_true rfl,(mask hu g084 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩)⟩
    have win85 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
      ⟨g085,of_decide_eq_true rfl,(mask hu g085 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩)⟩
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
        (fun m7 ↦ win56 m3 m4 m7)
        (fun m8 ↦ win82 m4 m8)
        (fun m9 ↦ win81 m4 m9)
        (fun m10 ↦ win85 m3 m10)
        (fun m11 ↦ win84 m3 m11)
        (fun m12 ↦ win80 m4 m12)
    have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
      fork5
        (fun m7 ↦ win79 m5 m7)
        (fun m8 ↦ win55 m3 m5 m8)
        (fun m9 ↦ win54 m3 m5 m9)
        (fun m10 ↦ win85 m3 m10)
        (fun m11 ↦ win84 m3 m11)
        (fun m12 ↦ win83 m3 m12)
    have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
      fork5
        (fun m7 ↦ win78 m6 m7)
        (fun m8 ↦ win53 m3 m6 m8)
        (fun m9 ↦ win52 m3 m6 m9)
        (fun m10 ↦ win85 m3 m10)
        (fun m11 ↦ win84 m3 m11)
        (fun m12 ↦ win83 m3 m12)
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
        (fun m10 ↦ win85 m3 m10)
        (fun m11 ↦ win84 m3 m11)
        (fun m12 ↦ win83 m3 m12)
    have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
      fork5
        (fun m7 ↦ win79 m5 m7)
        (fun m8 ↦ win82 m4 m8)
        (fun m9 ↦ win81 m4 m9)
        (fun m10 ↦ win51 m4 m5 m10)
        (fun m11 ↦ win50 m4 m5 m11)
        (fun m12 ↦ win80 m4 m12)
    have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
      fork5
        (fun m7 ↦ win78 m6 m7)
        (fun m8 ↦ win82 m4 m8)
        (fun m9 ↦ win81 m4 m9)
        (fun m10 ↦ win49 m4 m6 m10)
        (fun m11 ↦ win48 m4 m6 m11)
        (fun m12 ↦ win80 m4 m12)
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
        (fun m8 ↦ win82 m4 m8)
        (fun m9 ↦ win81 m4 m9)
        (fun m12 ↦ win80 m4 m12)
    have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
      fork4
        (fun m4 ↦ win56 m3 m4 m7)
        (fun m5 ↦ win79 m5 m7)
        (fun m6 ↦ win78 m6 m7)
        (fun m10 ↦ win85 m3 m10)
        (fun m11 ↦ win84 m3 m11)
        (fun m12 ↦ win77 m7 m12)
    have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
      fork4
        (fun m4 ↦ win82 m4 m8)
        (fun m5 ↦ win79 m5 m7)
        (fun m6 ↦ win78 m6 m7)
        (fun m10 ↦ win47 m7 m8 m10)
        (fun m11 ↦ win46 m7 m8 m11)
        (fun m12 ↦ win77 m7 m12)
    have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
      fork4
        (fun m4 ↦ win81 m4 m9)
        (fun m5 ↦ win79 m5 m7)
        (fun m6 ↦ win78 m6 m7)
        (fun m10 ↦ win45 m7 m9 m10)
        (fun m11 ↦ win44 m7 m9 m11)
        (fun m12 ↦ win77 m7 m12)
    have split10 (m7 : ¬G.Adj 2 3) : R :=
      fork3
        (fun m3 ↦ split7 m3 m7)
        (fun m5 ↦ win79 m5 m7)
        (fun m6 ↦ win78 m6 m7)
        (fun m8 ↦ split8 m7 m8)
        (fun m9 ↦ split9 m7 m9)
        (fun m12 ↦ win77 m7 m12)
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
theorem cell132_4 : Cell l132 4 224 22 6 cats132_4 win_132_4 :=
  finish quality132_4 tops132_4 upper_132_4 values_132_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok132_5_g129 : Sound l132 5 full132 (g129,[(2,3)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,0,0,2,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g132 : Sound l132 5 full132 (g132,[(1,3)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,0,1,0,2,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g133 : Sound l132 5 full132 (g133,[(1,2)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,0,0,1,2,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g131 : Sound l132 5 full132 (g131,[(1,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,0,1,2,0,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g130 : Sound l132 5 full132 (g130,[(1,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,0,1,2,3,0],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g128 : Sound l132 5 full132 (g128,[(2,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,0,2,0,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g127 : Sound l132 5 full132 (g127,[(2,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,0,2,3,0],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g126 : Sound l132 5 full132 (g126,[(3,4)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,2,0,0,3],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g125 : Sound l132 5 full132 (g125,[(3,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,2,0,3,0],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok132_5_g124 : Sound l132 5 full132 (g124,[(4,5)]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,1,2,3,0,0],[0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats132_5 : List (Entry 5) := [
  (g129,[(2,3)]),
  (g132,[(1,3)]),
  (g133,[(1,2)]),
  (g131,[(1,4)]),
  (g130,[(1,5)]),
  (g128,[(2,4)]),
  (g127,[(2,5)]),
  (g126,[(3,4)]),
  (g125,[(3,5)]),
  (g124,[(4,5)])]
theorem quality132_5 : Quality l132 5 full132 cats132_5 :=
  mkQuality (C := cats132_5) (cons (p := Sound l132 5 full132) ok132_5_g129 (
    cons (p := Sound l132 5 full132) ok132_5_g132 (
    cons (p := Sound l132 5 full132) ok132_5_g133 (
    cons (p := Sound l132 5 full132) ok132_5_g131 (
    cons (p := Sound l132 5 full132) ok132_5_g130 (
    cons (p := Sound l132 5 full132) ok132_5_g128 (
    cons (p := Sound l132 5 full132) ok132_5_g127 (
    cons (p := Sound l132 5 full132) ok132_5_g126 (
    cons (p := Sound l132 5 full132) ok132_5_g125 (
    cons (p := Sound l132 5 full132) ok132_5_g124 (
    nil)))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops132_5 : Tops l132 5 (cats132_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats132_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_132 G h
    have win124 (m12 : ¬G.Adj 4 5) : R :=
      ⟨g124,of_decide_eq_true rfl,(mask hu g124 [(4,5)] rfl ⟨m12,trivial⟩)⟩
    have win125 (m11 : ¬G.Adj 3 5) : R :=
      ⟨g125,of_decide_eq_true rfl,(mask hu g125 [(3,5)] rfl ⟨m11,trivial⟩)⟩
    have win126 (m10 : ¬G.Adj 3 4) : R :=
      ⟨g126,of_decide_eq_true rfl,(mask hu g126 [(3,4)] rfl ⟨m10,trivial⟩)⟩
    have win127 (m9 : ¬G.Adj 2 5) : R :=
      ⟨g127,of_decide_eq_true rfl,(mask hu g127 [(2,5)] rfl ⟨m9,trivial⟩)⟩
    have win128 (m8 : ¬G.Adj 2 4) : R :=
      ⟨g128,of_decide_eq_true rfl,(mask hu g128 [(2,4)] rfl ⟨m8,trivial⟩)⟩
    have win129 (m7 : ¬G.Adj 2 3) : R :=
      ⟨g129,of_decide_eq_true rfl,(mask hu g129 [(2,3)] rfl ⟨m7,trivial⟩)⟩
    have win130 (m6 : ¬G.Adj 1 5) : R :=
      ⟨g130,of_decide_eq_true rfl,(mask hu g130 [(1,5)] rfl ⟨m6,trivial⟩)⟩
    have win131 (m5 : ¬G.Adj 1 4) : R :=
      ⟨g131,of_decide_eq_true rfl,(mask hu g131 [(1,4)] rfl ⟨m5,trivial⟩)⟩
    have win132 (m4 : ¬G.Adj 1 3) : R :=
      ⟨g132,of_decide_eq_true rfl,(mask hu g132 [(1,3)] rfl ⟨m4,trivial⟩)⟩
    have win133 (m3 : ¬G.Adj 1 2) : R :=
      ⟨g133,of_decide_eq_true rfl,(mask hu g133 [(1,2)] rfl ⟨m3,trivial⟩)⟩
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
        (fun m3 ↦ win133 m3)
        (fun m4 ↦ win132 m4)
        (fun m5 ↦ win131 m5)
        (fun m6 ↦ win130 m6)
        (fun m7 ↦ win129 m7)
        (fun m8 ↦ win128 m8)
        (fun m9 ↦ win127 m9)
        (fun m10 ↦ win126 m10)
        (fun m11 ↦ win125 m11)
        (fun m12 ↦ win124 m12)
    exact split0
  )
theorem cell132_5 : Cell l132 5 360 10 3 cats132_5 win_132_5 :=
  finish quality132_5 tops132_5 upper_132_5 values_132_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok132_6_g186 : Sound l132 6 full132 (g186,[]) :=
  check (fun i j => (([[0,1,2,3,0,0],[0,0,1,2,3,4],[0,0,0,0,0,1]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats132_6 : List (Entry 5) := [
  (g186,[])]
theorem quality132_6 : Quality l132 6 full132 cats132_6 :=
  mkQuality (C := cats132_6) (cons (p := Sound l132 6 full132) ok132_6_g186 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops132_6 (r : ℕ) : Tops l132 r (cats132_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats132_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_132 G h
    have win186 : R :=
      ⟨g186,of_decide_eq_true rfl,(mask hu g186 [] rfl trivial)⟩
    exact win186
  )
theorem cell132_6 {r : ℕ} (hr : 6 ≤ r) : Cell l132 r 540 1 1 cats132_6 win_132_6 :=
  finish (relax hr quality132_6) (tops132_6 r) (fun G h _ => upper_132_6 G h) values_132_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
