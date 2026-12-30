import Count25.Cover
import Count25.Local.C00
import Count25.Local.C01

/-! # Exact upper bound and equality for the levels (1, 2, 2) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l122 : Fin 5 → ℕ := fun i ↦ ([0, 1, 1, 2, 2] : List ℕ).get i

def full122 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 4000000 in
theorem band_122 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l122) :
    G ≤ graph full122 := band h _ (of_decide_eq_true rfl)

def win_122_4 : List (List (Fin 5 × Fin 5)) := [g015]

set_option maxHeartbeats 4000000 in
theorem upper_122_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l122) (hf : G.CliqueFree 4) :
    Bound G 24 (Winners win_122_4) :=
  let R := Bound G 24 (Winners win_122_4)
  have hu := band_122 G h
  have win10 (m7 : ¬G.Adj 3 4) : R :=
    lower (mask hu g010 [(3,4)] rfl ⟨m7,trivial⟩)
      g010_count (of_decide_eq_true rfl)
  have win11 (m6 : ¬G.Adj 2 4) : R :=
    lower (mask hu g011 [(2,4)] rfl ⟨m6,trivial⟩)
      g011_count (of_decide_eq_true rfl)
  have win12 (m5 : ¬G.Adj 2 3) : R :=
    lower (mask hu g012 [(2,3)] rfl ⟨m5,trivial⟩)
      g012_count (of_decide_eq_true rfl)
  have win13 (m4 : ¬G.Adj 1 4) : R :=
    lower (mask hu g013 [(1,4)] rfl ⟨m4,trivial⟩)
      g013_count (of_decide_eq_true rfl)
  have win14 (m3 : ¬G.Adj 1 3) : R :=
    lower (mask hu g014 [(1,3)] rfl ⟨m3,trivial⟩)
      g014_count (of_decide_eq_true rfl)
  have win15 (m2 : ¬G.Adj 1 2) : R :=
    tie (mask hu g015 [(1,2)] rfl ⟨m2,trivial⟩)
      g015_count (of_decide_eq_true rfl) ⟨g015, of_decide_eq_true rfl, rfl⟩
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
  split0

theorem values_122_4 : AllCount 24 win_122_4 :=
  ⟨g015_count, trivial⟩

def win_122_5 : List (List (Fin 5 × Fin 5)) := [g022]

set_option maxHeartbeats 4000000 in
theorem upper_122_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l122) :
    Bound G 40 (Winners win_122_5) :=
  let R := Bound G 40 (Winners win_122_5)
  have hu := band_122 G h
  have win22 : R :=
    tie (mask hu g022 [] rfl trivial)
      g022_count (of_decide_eq_true rfl) ⟨g022, of_decide_eq_true rfl, rfl⟩
  win22

theorem values_122_5 : AllCount 40 win_122_5 :=
  ⟨g022_count, trivial⟩

end Count25.Local
