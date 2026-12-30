import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok1221_4_g034 : Sound l1221 4 full1221 (g034,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,2,0,0,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1221_4_g042 : Sound l1221 4 full1221 (g042,[(1,2)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,0,1,2,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1221_4_g040 : Sound l1221 4 full1221 (g040,[(1,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,0,2,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1221_4_g038 : Sound l1221 4 full1221 (g038,[(1,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,0,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1221_4_g036 : Sound l1221 4 full1221 (g036,[(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,0,2,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1221_4_g035 : Sound l1221 4 full1221 (g035,[(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,1,0,2,0,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1221_4 : List (Entry 5) := [
  (g034,[(3,4)]),
  (g042,[(1,2)]),
  (g040,[(1,3)]),
  (g038,[(1,4)]),
  (g036,[(2,3)]),
  (g035,[(2,4)])]
theorem quality1221_4 : Quality l1221 4 full1221 cats1221_4 :=
  mkQuality (C := cats1221_4) (cons (p := Sound l1221 4 full1221) ok1221_4_g034 (
    cons (p := Sound l1221 4 full1221) ok1221_4_g042 (
    cons (p := Sound l1221 4 full1221) ok1221_4_g040 (
    cons (p := Sound l1221 4 full1221) ok1221_4_g038 (
    cons (p := Sound l1221 4 full1221) ok1221_4_g036 (
    cons (p := Sound l1221 4 full1221) ok1221_4_g035 (
    nil)))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1221_4 : Tops l1221 4 (cats1221_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1221_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1221 G h
    have win34 (m7 : ¬G.Adj 3 4) : R :=
      ⟨g034,of_decide_eq_true rfl,(mask hu g034 [(3,4)] rfl ⟨m7,trivial⟩)⟩
    have win35 (m6 : ¬G.Adj 2 4) : R :=
      ⟨g035,of_decide_eq_true rfl,(mask hu g035 [(2,4)] rfl ⟨m6,trivial⟩)⟩
    have win36 (m5 : ¬G.Adj 2 3) : R :=
      ⟨g036,of_decide_eq_true rfl,(mask hu g036 [(2,3)] rfl ⟨m5,trivial⟩)⟩
    have win38 (m4 : ¬G.Adj 1 4) : R :=
      ⟨g038,of_decide_eq_true rfl,(mask hu g038 [(1,4)] rfl ⟨m4,trivial⟩)⟩
    have win40 (m3 : ¬G.Adj 1 3) : R :=
      ⟨g040,of_decide_eq_true rfl,(mask hu g040 [(1,3)] rfl ⟨m3,trivial⟩)⟩
    have win42 (m2 : ¬G.Adj 1 2) : R :=
      ⟨g042,of_decide_eq_true rfl,(mask hu g042 [(1,2)] rfl ⟨m2,trivial⟩)⟩
    have fork0
        (c2 : (¬G.Adj 1 2) → R)
        (c3 : (¬G.Adj 1 3) → R)
        (c4 : (¬G.Adj 1 4) → R)
        (c5 : (¬G.Adj 2 3) → R)
        (c6 : (¬G.Adj 2 4) → R)
        (c7 : (¬G.Adj 3 4) → R)
        : R :=
      Classical.byContradiction fun no ↦
        notComplete hf [1, 2, 3, 4] rfl
          ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
           Classical.byContradiction (fun m ↦ no (c3 m)),
           Classical.byContradiction (fun m ↦ no (c4 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
           Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m2 ↦ win42 m2)
        (fun m3 ↦ win40 m3)
        (fun m4 ↦ win38 m4)
        (fun m5 ↦ win36 m5)
        (fun m6 ↦ win35 m6)
        (fun m7 ↦ win34 m7)
    exact split0
  )
theorem cell1221_4 : Cell l1221 4 60 6 2 cats1221_4 win_1221_4 :=
  finish quality1221_4 tops1221_4 upper_1221_4 values_1221_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1221_5_g061 : Sound l1221 5 full1221 (g061,[]) :=
  check (fun i j => (([[0,1,2,0,0,0],[0,0,1,2,3,0],[0,0,0,0,1,2],[0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1221_5 : List (Entry 5) := [
  (g061,[])]
theorem quality1221_5 : Quality l1221 5 full1221 cats1221_5 :=
  mkQuality (C := cats1221_5) (cons (p := Sound l1221 5 full1221) ok1221_5_g061 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1221_5 (r : ℕ) : Tops l1221 r (cats1221_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats1221_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1221 G h
    have win61 : R :=
      ⟨g061,of_decide_eq_true rfl,(mask hu g061 [] rfl trivial)⟩
    exact win61
  )
theorem cell1221_5 {r : ℕ} (hr : 5 ≤ r) : Cell l1221 r 100 1 1 cats1221_5 win_1221_5 :=
  finish (relax hr quality1221_5) (tops1221_5 r) (fun G h _ => upper_1221_5 G h) values_1221_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
