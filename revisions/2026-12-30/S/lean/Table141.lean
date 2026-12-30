import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok141_4_g121 : Sound l141 4 full141 (g121,[(1,4),(2,3)]) :=
  check (fun i j => (([[2,0,1,1,0,0],[0,0,1,1,0,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g122 : Sound l141 4 full141 (g122,[(1,3),(2,4)]) :=
  check (fun i j => (([[2,0,1,0,1,0],[0,0,1,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g123 : Sound l141 4 full141 (g123,[(1,2),(3,4)]) :=
  check (fun i j => (([[2,0,0,1,1,0],[0,0,0,1,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g076 : Sound l141 4 full141 (g076,[(1,2),(1,3),(2,3)]) :=
  check (fun i j => (([[1,0,0,0,2,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g075 : Sound l141 4 full141 (g075,[(1,2),(1,4),(2,4)]) :=
  check (fun i j => (([[1,0,0,2,0,0],[0,0,0,1,0,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g074 : Sound l141 4 full141 (g074,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[1,0,2,0,0,0],[0,0,1,0,0,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_4_g073 : Sound l141 4 full141 (g073,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[1,2,0,0,0,0],[0,1,0,0,0,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats141_4 : List (Entry 5) := [
  (g121,[(1,4),(2,3)]),
  (g122,[(1,3),(2,4)]),
  (g123,[(1,2),(3,4)]),
  (g076,[(1,2),(1,3),(2,3)]),
  (g075,[(1,2),(1,4),(2,4)]),
  (g074,[(1,3),(1,4),(3,4)]),
  (g073,[(2,3),(2,4),(3,4)])]
theorem quality141_4 : Quality l141 4 full141 cats141_4 :=
  mkQuality (C := cats141_4) (cons (p := Sound l141 4 full141) ok141_4_g121 (
    cons (p := Sound l141 4 full141) ok141_4_g122 (
    cons (p := Sound l141 4 full141) ok141_4_g123 (
    cons (p := Sound l141 4 full141) ok141_4_g076 (
    cons (p := Sound l141 4 full141) ok141_4_g075 (
    cons (p := Sound l141 4 full141) ok141_4_g074 (
    cons (p := Sound l141 4 full141) ok141_4_g073 (
    nil))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops141_4 : Tops l141 4 (cats141_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats141_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_141 G h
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
    have win73 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 4) : R :=
      ⟨g073,of_decide_eq_true rfl,(mask hu g073 [(2,3),(2,4),(3,4)] rfl ⟨m8,m9,m11,trivial⟩)⟩
    have win74 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 4) : R :=
      ⟨g074,of_decide_eq_true rfl,(mask hu g074 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m11,trivial⟩)⟩
    have win75 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 4) : R :=
      ⟨g075,of_decide_eq_true rfl,(mask hu g075 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m9,trivial⟩)⟩
    have win76 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 3) : R :=
      ⟨g076,of_decide_eq_true rfl,(mask hu g076 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m8,trivial⟩)⟩
    have win121 (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 3) : R :=
      ⟨g121,of_decide_eq_true rfl,(mask hu g121 [(1,4),(2,3)] rfl ⟨m6,m8,trivial⟩)⟩
    have win122 (m5 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 4) : R :=
      ⟨g122,of_decide_eq_true rfl,(mask hu g122 [(1,3),(2,4)] rfl ⟨m5,m9,trivial⟩)⟩
    have win123 (m4 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 4) : R :=
      ⟨g123,of_decide_eq_true rfl,(mask hu g123 [(1,2),(3,4)] rfl ⟨m4,m11,trivial⟩)⟩
    have fork3
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c8 : (¬G.Adj 2 3) → R)
        (c9 : (¬G.Adj 2 4) → R)
        (c11 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [0, 2, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
           Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
           Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m8 ↦ win76 m4 m5 m8)
        (fun m9 ↦ win122 m5 m9)
        (fun m11 ↦ win123 m4 m11)
    have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m8 ↦ win121 m6 m8)
        (fun m9 ↦ win75 m4 m6 m9)
        (fun m11 ↦ win123 m4 m11)
    have fork2
        (c0 : (¬G.Adj 0 1) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c11 : (¬G.Adj 3 4) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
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
        (fun m11 ↦ win123 m4 m11)
    have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
      fork3
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m8 ↦ win121 m6 m8)
        (fun m9 ↦ win122 m5 m9)
        (fun m11 ↦ win74 m5 m6 m11)
    have fork1
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c9 : (¬G.Adj 2 4) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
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
        (fun m9 ↦ win122 m5 m9)
    have split5 (m4 : ¬G.Adj 1 2) (m8 : ¬G.Adj 2 3) : R :=
      fork2
        (fun m0 ↦ bad0 m0)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m5 ↦ win76 m4 m5 m8)
        (fun m6 ↦ win121 m6 m8)
        (fun m11 ↦ win123 m4 m11)
    have split6 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) : R :=
      fork2
        (fun m0 ↦ bad0 m0)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m5 ↦ win122 m5 m9)
        (fun m6 ↦ win121 m6 m8)
        (fun m11 ↦ win73 m8 m9 m11)
    have split7 (m8 : ¬G.Adj 2 3) : R :=
      fork1
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m3 ↦ bad3 m3)
        (fun m4 ↦ split5 m4 m8)
        (fun m6 ↦ win121 m6 m8)
        (fun m9 ↦ split6 m8 m9)
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c8 : (¬G.Adj 2 3) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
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
        (fun m8 ↦ split7 m8)
    exact split8
  )
theorem cell141_4 : Cell l141 4 384 7 3 cats141_4 win_141_4 :=
  finish quality141_4 tops141_4 upper_141_4 values_141_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok141_5_g180 : Sound l141 5 full141 (g180,[(3,4)]) :=
  check (fun i j => (([[1,2,3,0,0,0],[0,1,2,0,0,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_5_g181 : Sound l141 5 full141 (g181,[(2,4)]) :=
  check (fun i j => (([[1,2,0,3,0,0],[0,1,0,2,0,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_5_g182 : Sound l141 5 full141 (g182,[(2,3)]) :=
  check (fun i j => (([[1,2,0,0,3,0],[0,1,0,0,2,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_5_g183 : Sound l141 5 full141 (g183,[(1,4)]) :=
  check (fun i j => (([[1,0,2,3,0,0],[0,0,1,2,0,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_5_g184 : Sound l141 5 full141 (g184,[(1,3)]) :=
  check (fun i j => (([[1,0,2,0,3,0],[0,0,1,0,2,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok141_5_g185 : Sound l141 5 full141 (g185,[(1,2)]) :=
  check (fun i j => (([[1,0,0,2,3,0],[0,0,0,1,2,3],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats141_5 : List (Entry 5) := [
  (g180,[(3,4)]),
  (g181,[(2,4)]),
  (g182,[(2,3)]),
  (g183,[(1,4)]),
  (g184,[(1,3)]),
  (g185,[(1,2)])]
theorem quality141_5 : Quality l141 5 full141 cats141_5 :=
  mkQuality (C := cats141_5) (cons (p := Sound l141 5 full141) ok141_5_g180 (
    cons (p := Sound l141 5 full141) ok141_5_g181 (
    cons (p := Sound l141 5 full141) ok141_5_g182 (
    cons (p := Sound l141 5 full141) ok141_5_g183 (
    cons (p := Sound l141 5 full141) ok141_5_g184 (
    cons (p := Sound l141 5 full141) ok141_5_g185 (
    nil)))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops141_5 : Tops l141 5 (cats141_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats141_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_141 G h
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
    have win180 (m11 : ¬G.Adj 3 4) : R :=
      ⟨g180,of_decide_eq_true rfl,(mask hu g180 [(3,4)] rfl ⟨m11,trivial⟩)⟩
    have win181 (m9 : ¬G.Adj 2 4) : R :=
      ⟨g181,of_decide_eq_true rfl,(mask hu g181 [(2,4)] rfl ⟨m9,trivial⟩)⟩
    have win182 (m8 : ¬G.Adj 2 3) : R :=
      ⟨g182,of_decide_eq_true rfl,(mask hu g182 [(2,3)] rfl ⟨m8,trivial⟩)⟩
    have win183 (m6 : ¬G.Adj 1 4) : R :=
      ⟨g183,of_decide_eq_true rfl,(mask hu g183 [(1,4)] rfl ⟨m6,trivial⟩)⟩
    have win184 (m5 : ¬G.Adj 1 3) : R :=
      ⟨g184,of_decide_eq_true rfl,(mask hu g184 [(1,3)] rfl ⟨m5,trivial⟩)⟩
    have win185 (m4 : ¬G.Adj 1 2) : R :=
      ⟨g185,of_decide_eq_true rfl,(mask hu g185 [(1,2)] rfl ⟨m4,trivial⟩)⟩
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 0 4) → R)
        (c4 : (¬G.Adj 1 2) → R)
        (c5 : (¬G.Adj 1 3) → R)
        (c6 : (¬G.Adj 1 4) → R)
        (c8 : (¬G.Adj 2 3) → R)
        (c9 : (¬G.Adj 2 4) → R)
        (c11 : (¬G.Adj 3 4) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
           Classical.byContradiction (fun m ↦ no (c9 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ bad3 m3)
        (fun m4 ↦ win185 m4)
        (fun m5 ↦ win184 m5)
        (fun m6 ↦ win183 m6)
        (fun m8 ↦ win182 m8)
        (fun m9 ↦ win181 m9)
        (fun m11 ↦ win180 m11)
    exact split0
  )
theorem cell141_5 : Cell l141 5 576 6 6 cats141_5 win_141_5 :=
  finish quality141_5 tops141_5 upper_141_5 values_141_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok141_6_g231 : Sound l141 6 full141 (g231,[]) :=
  check (fun i j => (([[0,1,2,3,4,0],[0,0,1,2,3,4],[0,0,0,0,0,0]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats141_6 : List (Entry 5) := [
  (g231,[])]
theorem quality141_6 : Quality l141 6 full141 cats141_6 :=
  mkQuality (C := cats141_6) (cons (p := Sound l141 6 full141) ok141_6_g231 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops141_6 (r : ℕ) : Tops l141 r (cats141_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats141_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_141 G h
    have win231 : R :=
      ⟨g231,of_decide_eq_true rfl,(mask hu g231 [] rfl trivial)⟩
    exact win231
  )
theorem cell141_6 {r : ℕ} (hr : 6 ≤ r) : Cell l141 r 864 1 1 cats141_6 win_141_6 :=
  finish (relax hr quality141_6) (tops141_6 r) (fun G h _ => upper_141_6 G h) values_141_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
