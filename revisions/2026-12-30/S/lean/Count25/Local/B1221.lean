import Count25.Cover
import Count25.Local.C02
import Count25.Local.C03

/-! # Exact upper bound and equality for the levels (1, 2, 2, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l1221 : Fin 6 → ℕ := fun i ↦ ([0, 1, 1, 2, 2, 3] : List ℕ).get i

def full1221 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 4000000 in
theorem band_1221 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l1221) :
    G ≤ graph full1221 := band h _ (of_decide_eq_true rfl)

def win_1221_4 : List (List (Fin 6 × Fin 6)) := [g034,g042]

set_option maxHeartbeats 4000000 in
theorem upper_1221_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l1221) (hf : G.CliqueFree 4) :
    Bound G 60 (Winners win_1221_4) :=
  let R := Bound G 60 (Winners win_1221_4)
  have hu := band_1221 G h
  have win34 (m7 : ¬G.Adj 3 4) : R :=
    tie (mask hu g034 [(3,4)] rfl ⟨m7,trivial⟩)
      g034_count (of_decide_eq_true rfl) ⟨g034, of_decide_eq_true rfl, rfl⟩
  have win35 (m6 : ¬G.Adj 2 4) : R :=
    lower (mask hu g035 [(2,4)] rfl ⟨m6,trivial⟩)
      g035_count (of_decide_eq_true rfl)
  have win36 (m5 : ¬G.Adj 2 3) : R :=
    lower (mask hu g036 [(2,3)] rfl ⟨m5,trivial⟩)
      g036_count (of_decide_eq_true rfl)
  have win38 (m4 : ¬G.Adj 1 4) : R :=
    lower (mask hu g038 [(1,4)] rfl ⟨m4,trivial⟩)
      g038_count (of_decide_eq_true rfl)
  have win40 (m3 : ¬G.Adj 1 3) : R :=
    lower (mask hu g040 [(1,3)] rfl ⟨m3,trivial⟩)
      g040_count (of_decide_eq_true rfl)
  have win42 (m2 : ¬G.Adj 1 2) : R :=
    tie (mask hu g042 [(1,2)] rfl ⟨m2,trivial⟩)
      g042_count (of_decide_eq_true rfl) ⟨g042, of_decide_eq_true rfl, rfl⟩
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
  split0

theorem values_1221_4 : AllCount 60 win_1221_4 :=
  ⟨g034_count, g042_count, trivial⟩

def win_1221_5 : List (List (Fin 6 × Fin 6)) := [g061]

set_option maxHeartbeats 4000000 in
theorem upper_1221_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l1221) :
    Bound G 100 (Winners win_1221_5) :=
  let R := Bound G 100 (Winners win_1221_5)
  have hu := band_1221 G h
  have win61 : R :=
    tie (mask hu g061 [] rfl trivial)
      g061_count (of_decide_eq_true rfl) ⟨g061, of_decide_eq_true rfl, rfl⟩
  win61

theorem values_1221_5 : AllCount 100 win_1221_5 :=
  ⟨g061_count, trivial⟩

end Count25.Local
