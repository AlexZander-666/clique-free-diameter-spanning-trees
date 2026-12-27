import Count25.Cover
import Count25.Local.C00

/-! # Exact upper bound and equality for the levels (1, 3) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l13 : Fin 4 → ℕ := fun i ↦ ([0, 1, 1, 1] : List ℕ).get i

def full13 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

set_option maxHeartbeats 4000000 in
theorem band_13 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l13) :
    G ≤ graph full13 := band h _ (of_decide_eq_true rfl)

def win_13_4 : List (List (Fin 4 × Fin 4)) := [g001,g002,g003]

set_option maxHeartbeats 4000000 in
theorem upper_13_4 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l13) (hf : G.CliqueFree 4) :
    Bound G 8 (Winners win_13_4) :=
  let R := Bound G 8 (Winners win_13_4)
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
    tie (mask hu g001 [(2,3)] rfl ⟨m5,trivial⟩)
      g001_count (of_decide_eq_true rfl) ⟨g001, of_decide_eq_true rfl, rfl⟩
  have win2 (m4 : ¬G.Adj 1 3) : R :=
    tie (mask hu g002 [(1,3)] rfl ⟨m4,trivial⟩)
      g002_count (of_decide_eq_true rfl) ⟨g002, of_decide_eq_true rfl, rfl⟩
  have win3 (m3 : ¬G.Adj 1 2) : R :=
    tie (mask hu g003 [(1,2)] rfl ⟨m3,trivial⟩)
      g003_count (of_decide_eq_true rfl) ⟨g003, of_decide_eq_true rfl, rfl⟩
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
  split0

theorem values_13_4 : AllCount 8 win_13_4 :=
  ⟨g001_count, g002_count, g003_count, trivial⟩

def win_13_5 : List (List (Fin 4 × Fin 4)) := [g005]

set_option maxHeartbeats 4000000 in
theorem upper_13_5 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l13) :
    Bound G 16 (Winners win_13_5) :=
  let R := Bound G 16 (Winners win_13_5)
  have hu := band_13 G h
  have win5 : R :=
    tie (mask hu g005 [] rfl trivial)
      g005_count (of_decide_eq_true rfl) ⟨g005, of_decide_eq_true rfl, rfl⟩
  win5

theorem values_13_5 : AllCount 16 win_13_5 :=
  ⟨g005_count, trivial⟩

end Count25.Local
