import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok14_4_g016 : Sound l14 4 full14 (g016,[(1,4),(2,3)]) :=
  check (fun i j => (([[2,0,1,1,0],[0,0,1,2,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g017 : Sound l14 4 full14 (g017,[(1,3),(2,4)]) :=
  check (fun i j => (([[2,0,1,0,1],[0,0,1,0,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g018 : Sound l14 4 full14 (g018,[(1,2),(3,4)]) :=
  check (fun i j => (([[2,0,0,1,1],[0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g009 : Sound l14 4 full14 (g009,[(1,2),(1,3),(2,3)]) :=
  check (fun i j => (([[1,0,0,0,2],[0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g008 : Sound l14 4 full14 (g008,[(1,2),(1,4),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0],[0,0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g007 : Sound l14 4 full14 (g007,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0],[0,0,1,0,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_4_g006 : Sound l14 4 full14 (g006,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0],[0,1,0,0,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats14_4 : List (Entry 4) := [
  (g016,[(1,4),(2,3)]),
  (g017,[(1,3),(2,4)]),
  (g018,[(1,2),(3,4)]),
  (g009,[(1,2),(1,3),(2,3)]),
  (g008,[(1,2),(1,4),(2,4)]),
  (g007,[(1,3),(1,4),(3,4)]),
  (g006,[(2,3),(2,4),(3,4)])]
theorem quality14_4 : Quality l14 4 full14 cats14_4 :=
  mkQuality (C := cats14_4) (cons (p := Sound l14 4 full14) ok14_4_g016 (
    cons (p := Sound l14 4 full14) ok14_4_g017 (
    cons (p := Sound l14 4 full14) ok14_4_g018 (
    cons (p := Sound l14 4 full14) ok14_4_g009 (
    cons (p := Sound l14 4 full14) ok14_4_g008 (
    cons (p := Sound l14 4 full14) ok14_4_g007 (
    cons (p := Sound l14 4 full14) ok14_4_g006 (
    nil))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops14_4 : Tops l14 4 (cats14_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats14_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_14 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have bad3 (m3 : ¬G.Adj 0 4) : R :=
      (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
        (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
    have win6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g006,of_decide_eq_true rfl,(mask hu g006 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m9,trivial⟩)⟩
    have win7 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g007,of_decide_eq_true rfl,(mask hu g007 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m9,trivial⟩)⟩
    have win8 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g008,of_decide_eq_true rfl,(mask hu g008 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m8,trivial⟩)⟩
    have win9 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g009,of_decide_eq_true rfl,(mask hu g009 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m7,trivial⟩)⟩
    have win16 (m6 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
      ⟨g016,of_decide_eq_true rfl,(mask hu g016 [(1,4),(2,3)] rfl ⟨m6,m7,trivial⟩)⟩
    have win17 (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
      ⟨g017,of_decide_eq_true rfl,(mask hu g017 [(1,3),(2,4)] rfl ⟨m5,m8,trivial⟩)⟩
    have win18 (m4 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g018,of_decide_eq_true rfl,(mask hu g018 [(1,2),(3,4)] rfl ⟨m4,m9,trivial⟩)⟩
    have fork3
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c7 : (¬G.Adj 2 3) → R)
        (c8 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 2, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m7 ↦ win9 m4 m5 m7)
        (fun m8 ↦ win17 m5 m8)
        (fun m9 ↦ win18 m4 m9)
    have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m7 ↦ win16 m6 m7)
        (fun m8 ↦ win8 m4 m6 m8)
        (fun m9 ↦ win18 m4 m9)
    have fork2
        (c0 : (¬G.Adj 0 1) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c9 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 1, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split2 (m4 : ¬G.Adj 1 2) : R :=
      fork2
        (fun m0 ↦ bad0 m0)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m5 ↦ split0 m4 m5)
        (fun m6 ↦ split1 m4 m6)
        (fun m9 ↦ win18 m4 m9)
    have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m7 ↦ win16 m6 m7)
        (fun m8 ↦ win17 m5 m8)
        (fun m9 ↦ win7 m5 m6 m9)
    have fork1
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c8 : (¬G.Adj 2 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 1, 2, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
           Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split4 (m5 : ¬G.Adj 1 3) : R :=
      fork1
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m3 ↦ bad3 m3)
        (fun m4 ↦ split0 m4 m5)
        (fun m6 ↦ split3 m5 m6)
        (fun m8 ↦ win17 m5 m8)
    have split5 (m4 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
      fork2
        (fun m0 ↦ bad0 m0)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m5 ↦ win9 m4 m5 m7)
        (fun m6 ↦ win16 m6 m7)
        (fun m9 ↦ win18 m4 m9)
    have split6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
      fork2
        (fun m0 ↦ bad0 m0)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m5 ↦ win17 m5 m8)
        (fun m6 ↦ win16 m6 m7)
        (fun m9 ↦ win6 m7 m8 m9)
    have split7 (m7 : ¬G.Adj 2 3) : R :=
      fork1
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m3 ↦ bad3 m3)
        (fun m4 ↦ split5 m4 m7)
        (fun m6 ↦ win16 m6 m7)
        (fun m8 ↦ split6 m7 m8)
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c7 : (¬G.Adj 2 3) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 1, 2, 3] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
           Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split8 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m4 ↦ split2 m4)
        (fun m5 ↦ split4 m5)
        (fun m7 ↦ split7 m7)
    exact split8
  )
theorem cell14_4 : Cell l14 4 45 7 3 cats14_4 win_14_4 :=
  finish quality14_4 tops14_4 upper_14_4 values_14_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok14_5_g023 : Sound l14 5 full14 (g023,[(3,4)]) :=
  check (fun i j => (([[1,2,3,0,0],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_5_g024 : Sound l14 5 full14 (g024,[(2,4)]) :=
  check (fun i j => (([[1,2,0,3,0],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_5_g025 : Sound l14 5 full14 (g025,[(2,3)]) :=
  check (fun i j => (([[1,2,0,0,3],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_5_g026 : Sound l14 5 full14 (g026,[(1,4)]) :=
  check (fun i j => (([[1,0,2,3,0],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_5_g027 : Sound l14 5 full14 (g027,[(1,3)]) :=
  check (fun i j => (([[1,0,2,0,3],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok14_5_g028 : Sound l14 5 full14 (g028,[(1,2)]) :=
  check (fun i j => (([[1,0,0,2,3],[0,0,1,2,3]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats14_5 : List (Entry 4) := [
  (g023,[(3,4)]),
  (g024,[(2,4)]),
  (g025,[(2,3)]),
  (g026,[(1,4)]),
  (g027,[(1,3)]),
  (g028,[(1,2)])]
theorem quality14_5 : Quality l14 5 full14 cats14_5 :=
  mkQuality (C := cats14_5) (cons (p := Sound l14 5 full14) ok14_5_g023 (
    cons (p := Sound l14 5 full14) ok14_5_g024 (
    cons (p := Sound l14 5 full14) ok14_5_g025 (
    cons (p := Sound l14 5 full14) ok14_5_g026 (
    cons (p := Sound l14 5 full14) ok14_5_g027 (
    cons (p := Sound l14 5 full14) ok14_5_g028 (
    nil)))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops14_5 : Tops l14 5 (cats14_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats14_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_14 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have bad3 (m3 : ¬G.Adj 0 4) : R :=
      (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
        (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
    have win23 (m9 : ¬G.Adj 3 4) : R :=
      ⟨g023,of_decide_eq_true rfl,(mask hu g023 [(3,4)] rfl ⟨m9,trivial⟩)⟩
    have win24 (m8 : ¬G.Adj 2 4) : R :=
      ⟨g024,of_decide_eq_true rfl,(mask hu g024 [(2,4)] rfl ⟨m8,trivial⟩)⟩
    have win25 (m7 : ¬G.Adj 2 3) : R :=
      ⟨g025,of_decide_eq_true rfl,(mask hu g025 [(2,3)] rfl ⟨m7,trivial⟩)⟩
    have win26 (m6 : ¬G.Adj 1 4) : R :=
      ⟨g026,of_decide_eq_true rfl,(mask hu g026 [(1,4)] rfl ⟨m6,trivial⟩)⟩
    have win27 (m5 : ¬G.Adj 1 3) : R :=
      ⟨g027,of_decide_eq_true rfl,(mask hu g027 [(1,3)] rfl ⟨m5,trivial⟩)⟩
    have win28 (m4 : ¬G.Adj 1 2) : R :=
      ⟨g028,of_decide_eq_true rfl,(mask hu g028 [(1,2)] rfl ⟨m4,trivial⟩)⟩
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c7 : (¬G.Adj 2 3) → R)
        (c8 : (¬G.Adj 2 4) → R)
        (c9 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 1, 2, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
           Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
           Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           Classical.byContradiction (fun m ↦ no (c8 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m4 ↦ win28 m4)
        (fun m5 ↦ win27 m5)
        (fun m6 ↦ win26 m6)
        (fun m7 ↦ win25 m7)
        (fun m8 ↦ win24 m8)
        (fun m9 ↦ win23 m9)
    exact split0
  )
theorem cell14_5 : Cell l14 5 75 6 6 cats14_5 win_14_5 :=
  finish quality14_5 tops14_5 upper_14_5 values_14_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok14_6_g043 : Sound l14 6 full14 (g043,[]) :=
  check (fun i j => (([[0,1,2,3,4],[0,0,1,2,3]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats14_6 : List (Entry 4) := [
  (g043,[])]
theorem quality14_6 : Quality l14 6 full14 cats14_6 :=
  mkQuality (C := cats14_6) (cons (p := Sound l14 6 full14) ok14_6_g043 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops14_6 (r : ℕ) : Tops l14 r (cats14_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats14_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_14 G h
    have win43 : R :=
      ⟨g043,of_decide_eq_true rfl,(mask hu g043 [] rfl trivial)⟩
    exact win43
  )
theorem cell14_6 {r : ℕ} (hr : 6 ≤ r) : Cell l14 r 125 1 1 cats14_6 win_14_6 :=
  finish (relax hr quality14_6) (tops14_6 r) (fun G h _ => upper_14_6 G h) values_14_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
