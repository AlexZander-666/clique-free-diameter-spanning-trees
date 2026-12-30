import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok131_4_g019 : Sound l131 4 full131 (g019,[(2,3)]) :=
  check (fun i j => (([[1,2,0,0,0],[0,1,0,0,2],[0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok131_4_g020 : Sound l131 4 full131 (g020,[(1,3)]) :=
  check (fun i j => (([[1,0,2,0,0],[0,0,1,0,2],[0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok131_4_g021 : Sound l131 4 full131 (g021,[(1,2)]) :=
  check (fun i j => (([[1,0,0,2,0],[0,0,0,1,2],[0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats131_4 : List (Entry 4) := [
  (g019,[(2,3)]),
  (g020,[(1,3)]),
  (g021,[(1,2)])]
theorem quality131_4 : Quality l131 4 full131 cats131_4 :=
  mkQuality (C := cats131_4) (cons (p := Sound l131 4 full131) ok131_4_g019 (
    cons (p := Sound l131 4 full131) ok131_4_g020 (
    cons (p := Sound l131 4 full131) ok131_4_g021 (
    nil))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops131_4 : Tops l131 4 (cats131_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats131_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_131 G h
    have bad0 (m0 : ¬G.Adj 0 1) : R :=
      (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
        (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
    have bad1 (m1 : ¬G.Adj 0 2) : R :=
      (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
        (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
    have bad2 (m2 : ¬G.Adj 0 3) : R :=
      (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
        (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
    have win19 (m6 : ¬G.Adj 2 3) : R :=
      ⟨g019,of_decide_eq_true rfl,(mask hu g019 [(2,3)] rfl ⟨m6,trivial⟩)⟩
    have win20 (m4 : ¬G.Adj 1 3) : R :=
      ⟨g020,of_decide_eq_true rfl,(mask hu g020 [(1,3)] rfl ⟨m4,trivial⟩)⟩
    have win21 (m3 : ¬G.Adj 1 2) : R :=
      ⟨g021,of_decide_eq_true rfl,(mask hu g021 [(1,2)] rfl ⟨m3,trivial⟩)⟩
    have fork0
        (c0 : (¬G.Adj 0 1) → R)
        (c1 : (¬G.Adj 0 2) → R)
        (c2 : (¬G.Adj 0 3) → R)
        (c3 : (¬G.Adj 1 2) → R)
        (c4 : (¬G.Adj 1 3) → R)
        (c6 : (¬G.Adj 2 3) → R)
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
           ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
           trivial⟩,
           trivial,
           trivial⟩
    have split0 : R :=
      fork0
        (fun m0 ↦ bad0 m0)
        (fun m1 ↦ bad1 m1)
        (fun m2 ↦ bad2 m2)
        (fun m3 ↦ win21 m3)
        (fun m4 ↦ win20 m4)
        (fun m6 ↦ win19 m6)
    exact split0
  )
theorem cell131_4 : Cell l131 4 45 3 3 cats131_4 win_131_4 :=
  finish quality131_4 tops131_4 upper_131_4 values_131_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok131_5_g029 : Sound l131 5 full131 (g029,[]) :=
  check (fun i j => (([[0,1,2,3,0],[0,0,1,2,3],[0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats131_5 : List (Entry 4) := [
  (g029,[])]
theorem quality131_5 : Quality l131 5 full131 cats131_5 :=
  mkQuality (C := cats131_5) (cons (p := Sound l131 5 full131) ok131_5_g029 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops131_5 (r : ℕ) : Tops l131 r (cats131_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats131_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_131 G h
    have win29 : R :=
      ⟨g029,of_decide_eq_true rfl,(mask hu g029 [] rfl trivial)⟩
    exact win29
  )
theorem cell131_5 {r : ℕ} (hr : 5 ≤ r) : Cell l131 r 75 1 1 cats131_5 win_131_5 :=
  finish (relax hr quality131_5) (tops131_5 r) (fun G h _ => upper_131_5 G h) values_131_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
