import Count25.Cover
import Count25.Local.C01

/-! # Exact upper bound and equality for the levels (1, 3, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l131 : Fin 5 → ℕ := fun i ↦ ([0, 1, 1, 1, 2] : List ℕ).get i

def full131 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 4000000 in
theorem band_131 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l131) :
    G ≤ graph full131 := band h _ (of_decide_eq_true rfl)

def win_131_4 : List (List (Fin 5 × Fin 5)) := [g019,g020,g021]

set_option maxHeartbeats 4000000 in
theorem upper_131_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l131) (hf : G.CliqueFree 4) :
    Bound G 45 (Winners win_131_4) :=
  let R := Bound G 45 (Winners win_131_4)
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
    tie (mask hu g019 [(2,3)] rfl ⟨m6,trivial⟩)
      g019_count (of_decide_eq_true rfl) ⟨g019, of_decide_eq_true rfl, rfl⟩
  have win20 (m4 : ¬G.Adj 1 3) : R :=
    tie (mask hu g020 [(1,3)] rfl ⟨m4,trivial⟩)
      g020_count (of_decide_eq_true rfl) ⟨g020, of_decide_eq_true rfl, rfl⟩
  have win21 (m3 : ¬G.Adj 1 2) : R :=
    tie (mask hu g021 [(1,2)] rfl ⟨m3,trivial⟩)
      g021_count (of_decide_eq_true rfl) ⟨g021, of_decide_eq_true rfl, rfl⟩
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
  split0

theorem values_131_4 : AllCount 45 win_131_4 :=
  ⟨g019_count, g020_count, g021_count, trivial⟩

def win_131_5 : List (List (Fin 5 × Fin 5)) := [g029]

set_option maxHeartbeats 4000000 in
theorem upper_131_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l131) :
    Bound G 75 (Winners win_131_5) :=
  let R := Bound G 75 (Winners win_131_5)
  have hu := band_131 G h
  have win29 : R :=
    tie (mask hu g029 [] rfl trivial)
      g029_count (of_decide_eq_true rfl) ⟨g029, of_decide_eq_true rfl, rfl⟩
  win29

theorem values_131_5 : AllCount 75 win_131_5 :=
  ⟨g029_count, trivial⟩

end Count25.Local
