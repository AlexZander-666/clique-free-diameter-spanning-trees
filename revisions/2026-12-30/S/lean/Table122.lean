import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok122_4_g015 : Sound l122 4 full122 (g015,[(1,2)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,0,0,1,2],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok122_4_g014 : Sound l122 4 full122 (g014,[(1,3)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,0,1,0,2],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok122_4_g013 : Sound l122 4 full122 (g013,[(1,4)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,0,1,2,0],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok122_4_g012 : Sound l122 4 full122 (g012,[(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,1,0,0,2],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok122_4_g011 : Sound l122 4 full122 (g011,[(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,1,0,2,0],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok122_4_g010 : Sound l122 4 full122 (g010,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0],[0,1,2,0,0],[0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats122_4 : List (Entry 4) := [
  (g015,[(1,2)]),
  (g014,[(1,3)]),
  (g013,[(1,4)]),
  (g012,[(2,3)]),
  (g011,[(2,4)]),
  (g010,[(3,4)])]
theorem quality122_4 : Quality l122 4 full122 cats122_4 :=
  mkQuality (C := cats122_4) (cons (p := Sound l122 4 full122) ok122_4_g015 (
    cons (p := Sound l122 4 full122) ok122_4_g014 (
    cons (p := Sound l122 4 full122) ok122_4_g013 (
    cons (p := Sound l122 4 full122) ok122_4_g012 (
    cons (p := Sound l122 4 full122) ok122_4_g011 (
    cons (p := Sound l122 4 full122) ok122_4_g010 (
    nil)))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops122_4 : Tops l122 4 (cats122_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats122_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_122 G h
    have win10 (m7 : ¬G.Adj 3 4) : R :=
      ⟨g010,of_decide_eq_true rfl,(mask hu g010 [(3,4)] rfl ⟨m7,trivial⟩)⟩
    have win11 (m6 : ¬G.Adj 2 4) : R :=
      ⟨g011,of_decide_eq_true rfl,(mask hu g011 [(2,4)] rfl ⟨m6,trivial⟩)⟩
    have win12 (m5 : ¬G.Adj 2 3) : R :=
      ⟨g012,of_decide_eq_true rfl,(mask hu g012 [(2,3)] rfl ⟨m5,trivial⟩)⟩
    have win13 (m4 : ¬G.Adj 1 4) : R :=
      ⟨g013,of_decide_eq_true rfl,(mask hu g013 [(1,4)] rfl ⟨m4,trivial⟩)⟩
    have win14 (m3 : ¬G.Adj 1 3) : R :=
      ⟨g014,of_decide_eq_true rfl,(mask hu g014 [(1,3)] rfl ⟨m3,trivial⟩)⟩
    have win15 (m2 : ¬G.Adj 1 2) : R :=
      ⟨g015,of_decide_eq_true rfl,(mask hu g015 [(1,2)] rfl ⟨m2,trivial⟩)⟩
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
        (fun m2 ↦ win15 m2)
        (fun m3 ↦ win14 m3)
        (fun m4 ↦ win13 m4)
        (fun m5 ↦ win12 m5)
        (fun m6 ↦ win11 m6)
        (fun m7 ↦ win10 m7)
    exact split0
  )
theorem cell122_4 : Cell l122 4 24 6 1 cats122_4 win_122_4 :=
  finish quality122_4 tops122_4 upper_122_4 values_122_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok122_5_g022 : Sound l122 5 full122 (g022,[]) :=
  check (fun i j => (([[0,1,2,0,0],[0,0,1,2,3],[0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats122_5 : List (Entry 4) := [
  (g022,[])]
theorem quality122_5 : Quality l122 5 full122 cats122_5 :=
  mkQuality (C := cats122_5) (cons (p := Sound l122 5 full122) ok122_5_g022 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops122_5 (r : ℕ) : Tops l122 r (cats122_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats122_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_122 G h
    have win22 : R :=
      ⟨g022,of_decide_eq_true rfl,(mask hu g022 [] rfl trivial)⟩
    exact win22
  )
theorem cell122_5 {r : ℕ} (hr : 5 ≤ r) : Cell l122 r 40 1 1 cats122_5 win_122_5 :=
  finish (relax hr quality122_5) (tops122_5 r) (fun G h _ => upper_122_5 G h) values_122_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
