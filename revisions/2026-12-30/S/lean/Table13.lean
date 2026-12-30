import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok13_4_g001 : Sound l13 4 full13 (g001,[(2,3)]) :=
  check (fun i j => (([[1,2,0,0],[0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok13_4_g002 : Sound l13 4 full13 (g002,[(1,3)]) :=
  check (fun i j => (([[1,0,2,0],[0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok13_4_g003 : Sound l13 4 full13 (g003,[(1,2)]) :=
  check (fun i j => (([[1,0,0,2],[0,0,1,2]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats13_4 : List (Entry 3) := [
  (g001,[(2,3)]),
  (g002,[(1,3)]),
  (g003,[(1,2)])]
theorem quality13_4 : Quality l13 4 full13 cats13_4 :=
  mkQuality (C := cats13_4) (cons (p := Sound l13 4 full13) ok13_4_g001 (
    cons (p := Sound l13 4 full13) ok13_4_g002 (
    cons (p := Sound l13 4 full13) ok13_4_g003 (
    nil))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops13_4 : Tops l13 4 (cats13_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats13_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_13 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have win1 (m5 : ¬G.Adj 2 3) : R :=
      ⟨g001,of_decide_eq_true rfl,(mask hu g001 [(2,3)] rfl ⟨m5,trivial⟩)⟩
    have win2 (m4 : ¬G.Adj 1 3) : R :=
      ⟨g002,of_decide_eq_true rfl,(mask hu g002 [(1,3)] rfl ⟨m4,trivial⟩)⟩
    have win3 (m3 : ¬G.Adj 1 2) : R :=
      ⟨g003,of_decide_eq_true rfl,(mask hu g003 [(1,2)] rfl ⟨m3,trivial⟩)⟩
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 1 2) → R)
        (c4 : (¬G.Adj 1 3) → R)
        (c5 : (¬G.Adj 2 3) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ win3 m3)
        (fun m4 ↦ win2 m4)
        (fun m5 ↦ win1 m5)
    exact split0
  )
theorem cell13_4 : Cell l13 4 8 3 3 cats13_4 win_13_4 :=
  finish quality13_4 tops13_4 upper_13_4 values_13_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok13_5_g005 : Sound l13 5 full13 (g005,[]) :=
  check (fun i j => (([[0,1,2,3],[0,0,1,2]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats13_5 : List (Entry 3) := [
  (g005,[])]
theorem quality13_5 : Quality l13 5 full13 cats13_5 :=
  mkQuality (C := cats13_5) (cons (p := Sound l13 5 full13) ok13_5_g005 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops13_5 (r : ℕ) : Tops l13 r (cats13_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats13_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_13 G h
    have win5 : R :=
      ⟨g005,of_decide_eq_true rfl,(mask hu g005 [] rfl trivial)⟩
    exact win5
  )
theorem cell13_5 {r : ℕ} (hr : 5 ≤ r) : Cell l13 r 16 1 1 cats13_5 win_13_5 :=
  finish (relax hr quality13_5) (tops13_5 r) (fun G h _ => upper_13_5 G h) values_13_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
