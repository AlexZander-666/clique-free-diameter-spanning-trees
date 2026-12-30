import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok123_4_g070 : Sound l123 4 full123 (g070,[(1,2),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,0,2,1,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g071 : Sound l123 4 full123 (g071,[(1,2),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,0,1,2,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g072 : Sound l123 4 full123 (g072,[(1,2),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,0,1,1,2],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g041 : Sound l123 4 full123 (g041,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,0,2],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g039 : Sound l123 4 full123 (g039,[(1,3),(1,5),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,2,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g069 : Sound l123 4 full123 (g069,[(1,3),(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,1,2],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g068 : Sound l123 4 full123 (g068,[(1,3),(2,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,2,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g067 : Sound l123 4 full123 (g067,[(1,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,2,0,1,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g037 : Sound l123 4 full123 (g037,[(1,4),(1,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,0,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g066 : Sound l123 4 full123 (g066,[(1,4),(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,1,0,2],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g065 : Sound l123 4 full123 (g065,[(1,4),(2,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,0,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g064 : Sound l123 4 full123 (g064,[(1,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,2,1,0,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g063 : Sound l123 4 full123 (g063,[(1,5),(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,1,2,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g062 : Sound l123 4 full123 (g062,[(1,5),(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,1,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g060 : Sound l123 4 full123 (g060,[(1,5),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,2,1,1,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g033 : Sound l123 4 full123 (g033,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,0,0,2],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g032 : Sound l123 4 full123 (g032,[(2,3),(2,5),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,0,2,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g059 : Sound l123 4 full123 (g059,[(2,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,2,0,0,1,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g031 : Sound l123 4 full123 (g031,[(2,4),(2,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,2,0,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g058 : Sound l123 4 full123 (g058,[(2,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,2,0,1,0,1],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g057 : Sound l123 4 full123 (g057,[(2,5),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,2,0,1,1,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_4_g030 : Sound l123 4 full123 (g030,[(3,4),(3,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,2,0,0,0],[0,0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats123_4 : List (Entry 5) := [
  (g070,[(1,2),(4,5)]),
  (g071,[(1,2),(3,5)]),
  (g072,[(1,2),(3,4)]),
  (g041,[(1,3),(1,4),(3,4)]),
  (g039,[(1,3),(1,5),(3,5)]),
  (g069,[(1,3),(2,4)]),
  (g068,[(1,3),(2,5)]),
  (g067,[(1,3),(4,5)]),
  (g037,[(1,4),(1,5),(4,5)]),
  (g066,[(1,4),(2,3)]),
  (g065,[(1,4),(2,5)]),
  (g064,[(1,4),(3,5)]),
  (g063,[(1,5),(2,3)]),
  (g062,[(1,5),(2,4)]),
  (g060,[(1,5),(3,4)]),
  (g033,[(2,3),(2,4),(3,4)]),
  (g032,[(2,3),(2,5),(3,5)]),
  (g059,[(2,3),(4,5)]),
  (g031,[(2,4),(2,5),(4,5)]),
  (g058,[(2,4),(3,5)]),
  (g057,[(2,5),(3,4)]),
  (g030,[(3,4),(3,5),(4,5)])]
theorem quality123_4 : Quality l123 4 full123 cats123_4 :=
  mkQuality (C := cats123_4) (cons (p := Sound l123 4 full123) ok123_4_g070 (
    cons (p := Sound l123 4 full123) ok123_4_g071 (
    cons (p := Sound l123 4 full123) ok123_4_g072 (
    cons (p := Sound l123 4 full123) ok123_4_g041 (
    cons (p := Sound l123 4 full123) ok123_4_g039 (
    cons (p := Sound l123 4 full123) ok123_4_g069 (
    cons (p := Sound l123 4 full123) ok123_4_g068 (
    cons (p := Sound l123 4 full123) ok123_4_g067 (
    cons (p := Sound l123 4 full123) ok123_4_g037 (
    cons (p := Sound l123 4 full123) ok123_4_g066 (
    cons (p := Sound l123 4 full123) ok123_4_g065 (
    cons (p := Sound l123 4 full123) ok123_4_g064 (
    cons (p := Sound l123 4 full123) ok123_4_g063 (
    cons (p := Sound l123 4 full123) ok123_4_g062 (
    cons (p := Sound l123 4 full123) ok123_4_g060 (
    cons (p := Sound l123 4 full123) ok123_4_g033 (
    cons (p := Sound l123 4 full123) ok123_4_g032 (
    cons (p := Sound l123 4 full123) ok123_4_g059 (
    cons (p := Sound l123 4 full123) ok123_4_g031 (
    cons (p := Sound l123 4 full123) ok123_4_g058 (
    cons (p := Sound l123 4 full123) ok123_4_g057 (
    cons (p := Sound l123 4 full123) ok123_4_g030 (
    nil)))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops123_4 : Tops l123 4 (cats123_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats123_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_123 G h
    have bad2 (m3 : ¬G.Adj 1 3) (m6 : ¬G.Adj 2 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(1,3),(2,3)]
        (of_decide_eq_true rfl) ⟨m3,m6,trivial⟩).elim
    have bad3 (m4 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 4) : R :=
      (noPrev h 4 (of_decide_eq_true rfl) [(1,4),(2,4)]
        (of_decide_eq_true rfl) ⟨m4,m7,trivial⟩).elim
    have bad4 (m5 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 5) : R :=
      (noPrev h 5 (of_decide_eq_true rfl) [(1,5),(2,5)]
        (of_decide_eq_true rfl) ⟨m5,m8,trivial⟩).elim
    have win30 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g030,of_decide_eq_true rfl,(mask hu g030 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m11,trivial⟩)⟩
    have win31 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g031,of_decide_eq_true rfl,(mask hu g031 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m11,trivial⟩)⟩
    have win32 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g032,of_decide_eq_true rfl,(mask hu g032 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩)⟩
    have win33 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g033,of_decide_eq_true rfl,(mask hu g033 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩)⟩
    have win37 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g037,of_decide_eq_true rfl,(mask hu g037 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m11,trivial⟩)⟩
    have win39 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g039,of_decide_eq_true rfl,(mask hu g039 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩)⟩
    have win41 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g041,of_decide_eq_true rfl,(mask hu g041 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩)⟩
    have win57 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g057,of_decide_eq_true rfl,(mask hu g057 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩)⟩
    have win58 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g058,of_decide_eq_true rfl,(mask hu g058 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩)⟩
    have win59 (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g059,of_decide_eq_true rfl,(mask hu g059 [(2,3),(4,5)] rfl ⟨m6,m11,trivial⟩)⟩
    have win60 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g060,of_decide_eq_true rfl,(mask hu g060 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩)⟩
    have win62 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
      ⟨g062,of_decide_eq_true rfl,(mask hu g062 [(1,5),(2,4)] rfl ⟨m5,m7,trivial⟩)⟩
    have win63 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
      ⟨g063,of_decide_eq_true rfl,(mask hu g063 [(1,5),(2,3)] rfl ⟨m5,m6,trivial⟩)⟩
    have win64 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g064,of_decide_eq_true rfl,(mask hu g064 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩)⟩
    have win65 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
      ⟨g065,of_decide_eq_true rfl,(mask hu g065 [(1,4),(2,5)] rfl ⟨m4,m8,trivial⟩)⟩
    have win66 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) : R :=
      ⟨g066,of_decide_eq_true rfl,(mask hu g066 [(1,4),(2,3)] rfl ⟨m4,m6,trivial⟩)⟩
    have win67 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g067,of_decide_eq_true rfl,(mask hu g067 [(1,3),(4,5)] rfl ⟨m3,m11,trivial⟩)⟩
    have win68 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) : R :=
      ⟨g068,of_decide_eq_true rfl,(mask hu g068 [(1,3),(2,5)] rfl ⟨m3,m8,trivial⟩)⟩
    have win69 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) : R :=
      ⟨g069,of_decide_eq_true rfl,(mask hu g069 [(1,3),(2,4)] rfl ⟨m3,m7,trivial⟩)⟩
    have win70 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 5) : R :=
      ⟨g070,of_decide_eq_true rfl,(mask hu g070 [(1,2),(4,5)] rfl ⟨m2,m11,trivial⟩)⟩
    have win71 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g071,of_decide_eq_true rfl,(mask hu g071 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩)⟩
    have win72 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g072,of_decide_eq_true rfl,(mask hu g072 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩)⟩
    have fork4
        (c6 : (¬G.Adj 2 3) → R)
        (c7 : (¬G.Adj 2 4) → R)
        (c8 : (¬G.Adj 2 5) → R)
        (c9 : (¬G.Adj 3 4) → R)
        (c10 : (¬G.Adj 3 5) → R)
        (c11 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [2, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c6 m)),
           Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           Classical.byContradiction (fun m ↦ no (c10 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 (m2 : ¬G.Adj 1 2) (m3 : ¬G.Adj 1 3) : R :=
      fork4
        (fun m6 ↦ bad2 m3 m6)
        (fun m7 ↦ win69 m3 m7)
        (fun m8 ↦ win68 m3 m8)
        (fun m9 ↦ win72 m2 m9)
        (fun m10 ↦ win71 m2 m10)
        (fun m11 ↦ win67 m3 m11)
    have split1 (m2 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 4) : R :=
      fork4
        (fun m6 ↦ win66 m4 m6)
        (fun m7 ↦ bad3 m4 m7)
        (fun m8 ↦ win65 m4 m8)
        (fun m9 ↦ win72 m2 m9)
        (fun m10 ↦ win64 m4 m10)
        (fun m11 ↦ win70 m2 m11)
    have split2 (m2 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 5) : R :=
      fork4
        (fun m6 ↦ win63 m5 m6)
        (fun m7 ↦ win62 m5 m7)
        (fun m8 ↦ bad4 m5 m8)
        (fun m9 ↦ win60 m5 m9)
        (fun m10 ↦ win71 m2 m10)
        (fun m11 ↦ win70 m2 m11)
    have fork3
        (c3 : (¬G.Adj 1 3) → R)
        (c4 : (¬G.Adj 1 4) → R)
        (c5 : (¬G.Adj 1 5) → R)
        (c9 : (¬G.Adj 3 4) → R)
        (c10 : (¬G.Adj 3 5) → R)
        (c11 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           Classical.byContradiction (fun m ↦ no (c10 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split3 (m2 : ¬G.Adj 1 2) : R :=
      fork3
        (fun m3 ↦ split0 m2 m3)
        (fun m4 ↦ split1 m2 m4)
        (fun m5 ↦ split2 m2 m5)
        (fun m9 ↦ win72 m2 m9)
        (fun m10 ↦ win71 m2 m10)
        (fun m11 ↦ win70 m2 m11)
    have split4 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) : R :=
      fork4
        (fun m6 ↦ bad2 m3 m6)
        (fun m7 ↦ bad3 m4 m7)
        (fun m8 ↦ win65 m4 m8)
        (fun m9 ↦ win41 m3 m4 m9)
        (fun m10 ↦ win64 m4 m10)
        (fun m11 ↦ win67 m3 m11)
    have split5 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) : R :=
      fork4
        (fun m6 ↦ bad2 m3 m6)
        (fun m7 ↦ win62 m5 m7)
        (fun m8 ↦ bad4 m5 m8)
        (fun m9 ↦ win60 m5 m9)
        (fun m10 ↦ win39 m3 m5 m10)
        (fun m11 ↦ win67 m3 m11)
    have fork2
        (c2 : (¬G.Adj 1 2) → R)
        (c4 : (¬G.Adj 1 4) → R)
        (c5 : (¬G.Adj 1 5) → R)
        (c7 : (¬G.Adj 2 4) → R)
        (c8 : (¬G.Adj 2 5) → R)
        (c11 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split6 (m3 : ¬G.Adj 1 3) : R :=
      fork2
        (fun m2 ↦ split0 m2 m3)
        (fun m4 ↦ split4 m3 m4)
        (fun m5 ↦ split5 m3 m5)
        (fun m7 ↦ win69 m3 m7)
        (fun m8 ↦ win68 m3 m8)
        (fun m11 ↦ win67 m3 m11)
    have split7 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) : R :=
      fork4
        (fun m6 ↦ win63 m5 m6)
        (fun m7 ↦ bad3 m4 m7)
        (fun m8 ↦ bad4 m5 m8)
        (fun m9 ↦ win60 m5 m9)
        (fun m10 ↦ win64 m4 m10)
        (fun m11 ↦ win37 m4 m5 m11)
    have fork1
        (c2 : (¬G.Adj 1 2) → R)
        (c3 : (¬G.Adj 1 3) → R)
        (c5 : (¬G.Adj 1 5) → R)
        (c6 : (¬G.Adj 2 3) → R)
        (c8 : (¬G.Adj 2 5) → R)
        (c10 : (¬G.Adj 3 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 3, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split8 (m4 : ¬G.Adj 1 4) : R :=
      fork1
        (fun m2 ↦ split1 m2 m4)
        (fun m3 ↦ split4 m3 m4)
        (fun m5 ↦ split7 m4 m5)
        (fun m6 ↦ win66 m4 m6)
        (fun m8 ↦ win65 m4 m8)
        (fun m10 ↦ win64 m4 m10)
    have split9 (m2 : ¬G.Adj 1 2) (m6 : ¬G.Adj 2 3) : R :=
      fork3
        (fun m3 ↦ bad2 m3 m6)
        (fun m4 ↦ win66 m4 m6)
        (fun m5 ↦ win63 m5 m6)
        (fun m9 ↦ win72 m2 m9)
        (fun m10 ↦ win71 m2 m10)
        (fun m11 ↦ win59 m6 m11)
    have split10 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
      fork3
        (fun m3 ↦ bad2 m3 m6)
        (fun m4 ↦ bad3 m4 m7)
        (fun m5 ↦ win62 m5 m7)
        (fun m9 ↦ win33 m6 m7 m9)
        (fun m10 ↦ win58 m7 m10)
        (fun m11 ↦ win59 m6 m11)
    have split11 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
      fork3
        (fun m3 ↦ bad2 m3 m6)
        (fun m4 ↦ win65 m4 m8)
        (fun m5 ↦ bad4 m5 m8)
        (fun m9 ↦ win57 m8 m9)
        (fun m10 ↦ win32 m6 m8 m10)
        (fun m11 ↦ win59 m6 m11)
    have split12 (m6 : ¬G.Adj 2 3) : R :=
      fork2
        (fun m2 ↦ split9 m2 m6)
        (fun m4 ↦ win66 m4 m6)
        (fun m5 ↦ win63 m5 m6)
        (fun m7 ↦ split10 m6 m7)
        (fun m8 ↦ split11 m6 m8)
        (fun m11 ↦ win59 m6 m11)
    have split13 (m2 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 4) : R :=
      fork3
        (fun m3 ↦ win69 m3 m7)
        (fun m4 ↦ bad3 m4 m7)
        (fun m5 ↦ win62 m5 m7)
        (fun m9 ↦ win72 m2 m9)
        (fun m10 ↦ win58 m7 m10)
        (fun m11 ↦ win70 m2 m11)
    have split14 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
      fork3
        (fun m3 ↦ win68 m3 m8)
        (fun m4 ↦ bad3 m4 m7)
        (fun m5 ↦ bad4 m5 m8)
        (fun m9 ↦ win57 m8 m9)
        (fun m10 ↦ win58 m7 m10)
        (fun m11 ↦ win31 m7 m8 m11)
    have split15 (m7 : ¬G.Adj 2 4) : R :=
      fork1
        (fun m2 ↦ split13 m2 m7)
        (fun m3 ↦ win69 m3 m7)
        (fun m5 ↦ win62 m5 m7)
        (fun m6 ↦ split10 m6 m7)
        (fun m8 ↦ split14 m7 m8)
        (fun m10 ↦ win58 m7 m10)
    have split16 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 4) : R :=
      fork2
        (fun m2 ↦ win72 m2 m9)
        (fun m4 ↦ win41 m3 m4 m9)
        (fun m5 ↦ win60 m5 m9)
        (fun m7 ↦ win69 m3 m7)
        (fun m8 ↦ win57 m8 m9)
        (fun m11 ↦ win67 m3 m11)
    have split17 (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
      fork2
        (fun m2 ↦ win72 m2 m9)
        (fun m4 ↦ win66 m4 m6)
        (fun m5 ↦ win60 m5 m9)
        (fun m7 ↦ win33 m6 m7 m9)
        (fun m8 ↦ win57 m8 m9)
        (fun m11 ↦ win59 m6 m11)
    have split18 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) : R :=
      fork2
        (fun m2 ↦ win71 m2 m10)
        (fun m4 ↦ win64 m4 m10)
        (fun m5 ↦ win60 m5 m9)
        (fun m7 ↦ win58 m7 m10)
        (fun m8 ↦ win57 m8 m9)
        (fun m11 ↦ win30 m9 m10 m11)
    have split19 (m9 : ¬G.Adj 3 4) : R :=
      fork1
        (fun m2 ↦ win72 m2 m9)
        (fun m3 ↦ split16 m3 m9)
        (fun m5 ↦ win60 m5 m9)
        (fun m6 ↦ split17 m6 m9)
        (fun m8 ↦ win57 m8 m9)
        (fun m10 ↦ split18 m9 m10)
    have fork0
        (c2 : (¬G.Adj 1 2) → R)
        (c3 : (¬G.Adj 1 3) → R)
        (c4 : (¬G.Adj 1 4) → R)
        (c6 : (¬G.Adj 2 3) → R)
        (c7 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
           Classical.byContradiction (fun m ↦ no (c7 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split20 : R :=
      fork0
        (fun m2 ↦ split3 m2)
        (fun m3 ↦ split6 m3)
        (fun m4 ↦ split8 m4)
        (fun m6 ↦ split12 m6)
        (fun m7 ↦ split15 m7)
        (fun m9 ↦ split19 m9)
    exact split20
  )
theorem cell123_4 : Cell l123 4 120 22 3 cats123_4 win_123_4 :=
  finish quality123_4 tops123_4 upper_123_4 values_123_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok123_5_g095 : Sound l123 5 full123 (g095,[(1,2)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,0,1,2,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g094 : Sound l123 5 full123 (g094,[(1,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,2,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g093 : Sound l123 5 full123 (g093,[(1,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,0,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g092 : Sound l123 5 full123 (g092,[(1,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,3,0],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g091 : Sound l123 5 full123 (g091,[(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,0,2,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g090 : Sound l123 5 full123 (g090,[(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,2,0,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g089 : Sound l123 5 full123 (g089,[(2,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,2,3,0],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g088 : Sound l123 5 full123 (g088,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,2,0,0,3],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g087 : Sound l123 5 full123 (g087,[(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,2,0,3,0],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok123_5_g086 : Sound l123 5 full123 (g086,[(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,2,3,0,0],[0,0,0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats123_5 : List (Entry 5) := [
  (g095,[(1,2)]),
  (g094,[(1,3)]),
  (g093,[(1,4)]),
  (g092,[(1,5)]),
  (g091,[(2,3)]),
  (g090,[(2,4)]),
  (g089,[(2,5)]),
  (g088,[(3,4)]),
  (g087,[(3,5)]),
  (g086,[(4,5)])]
theorem quality123_5 : Quality l123 5 full123 cats123_5 :=
  mkQuality (C := cats123_5) (cons (p := Sound l123 5 full123) ok123_5_g095 (
    cons (p := Sound l123 5 full123) ok123_5_g094 (
    cons (p := Sound l123 5 full123) ok123_5_g093 (
    cons (p := Sound l123 5 full123) ok123_5_g092 (
    cons (p := Sound l123 5 full123) ok123_5_g091 (
    cons (p := Sound l123 5 full123) ok123_5_g090 (
    cons (p := Sound l123 5 full123) ok123_5_g089 (
    cons (p := Sound l123 5 full123) ok123_5_g088 (
    cons (p := Sound l123 5 full123) ok123_5_g087 (
    cons (p := Sound l123 5 full123) ok123_5_g086 (
    nil)))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops123_5 : Tops l123 5 (cats123_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats123_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_123 G h
    have win86 (m11 : ¬G.Adj 4 5) : R :=
      ⟨g086,of_decide_eq_true rfl,(mask hu g086 [(4,5)] rfl ⟨m11,trivial⟩)⟩
    have win87 (m10 : ¬G.Adj 3 5) : R :=
      ⟨g087,of_decide_eq_true rfl,(mask hu g087 [(3,5)] rfl ⟨m10,trivial⟩)⟩
    have win88 (m9 : ¬G.Adj 3 4) : R :=
      ⟨g088,of_decide_eq_true rfl,(mask hu g088 [(3,4)] rfl ⟨m9,trivial⟩)⟩
    have win89 (m8 : ¬G.Adj 2 5) : R :=
      ⟨g089,of_decide_eq_true rfl,(mask hu g089 [(2,5)] rfl ⟨m8,trivial⟩)⟩
    have win90 (m7 : ¬G.Adj 2 4) : R :=
      ⟨g090,of_decide_eq_true rfl,(mask hu g090 [(2,4)] rfl ⟨m7,trivial⟩)⟩
    have win91 (m6 : ¬G.Adj 2 3) : R :=
      ⟨g091,of_decide_eq_true rfl,(mask hu g091 [(2,3)] rfl ⟨m6,trivial⟩)⟩
    have win92 (m5 : ¬G.Adj 1 5) : R :=
      ⟨g092,of_decide_eq_true rfl,(mask hu g092 [(1,5)] rfl ⟨m5,trivial⟩)⟩
    have win93 (m4 : ¬G.Adj 1 4) : R :=
      ⟨g093,of_decide_eq_true rfl,(mask hu g093 [(1,4)] rfl ⟨m4,trivial⟩)⟩
    have win94 (m3 : ¬G.Adj 1 3) : R :=
      ⟨g094,of_decide_eq_true rfl,(mask hu g094 [(1,3)] rfl ⟨m3,trivial⟩)⟩
    have win95 (m2 : ¬G.Adj 1 2) : R :=
      ⟨g095,of_decide_eq_true rfl,(mask hu g095 [(1,2)] rfl ⟨m2,trivial⟩)⟩
    have fork0
        (c2 : (¬G.Adj 1 2) → R)
        (c3 : (¬G.Adj 1 3) → R)
        (c4 : (¬G.Adj 1 4) → R)
        (c5 : (¬G.Adj 1 5) → R)
        (c6 : (¬G.Adj 2 3) → R)
        (c7 : (¬G.Adj 2 4) → R)
        (c8 : (¬G.Adj 2 5) → R)
        (c9 : (¬G.Adj 3 4) → R)
        (c10 : (¬G.Adj 3 5) → R)
        (c11 : (¬G.Adj 4 5) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 3, 4, 5] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
           Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           Classical.byContradiction (fun m ↦ no (c10 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m2 ↦ win95 m2)
        (fun m3 ↦ win94 m3)
        (fun m4 ↦ win93 m4)
        (fun m5 ↦ win92 m5)
        (fun m6 ↦ win91 m6)
        (fun m7 ↦ win90 m7)
        (fun m8 ↦ win89 m8)
        (fun m9 ↦ win88 m9)
        (fun m10 ↦ win87 m10)
        (fun m11 ↦ win86 m11)
    exact split0
  )
theorem cell123_5 : Cell l123 5 200 10 1 cats123_5 win_123_5 :=
  finish quality123_5 tops123_5 upper_123_5 values_123_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok123_6_g134 : Sound l123 6 full123 (g134,[]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,3,4],[0,0,0,0,1,2]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats123_6 : List (Entry 5) := [
  (g134,[])]
theorem quality123_6 : Quality l123 6 full123 cats123_6 :=
  mkQuality (C := cats123_6) (cons (p := Sound l123 6 full123) ok123_6_g134 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops123_6 (r : ℕ) : Tops l123 r (cats123_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats123_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_123 G h
    have win134 : R :=
      ⟨g134,of_decide_eq_true rfl,(mask hu g134 [] rfl trivial)⟩
    exact win134
  )
theorem cell123_6 {r : ℕ} (hr : 6 ≤ r) : Cell l123 r 300 1 1 cats123_6 win_123_6 :=
  finish (relax hr quality123_6) (tops123_6 r) (fun G h _ => upper_123_6 G h) values_123_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
