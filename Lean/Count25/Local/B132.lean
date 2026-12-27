import Count25.Cover
import Count25.Local.C02
import Count25.Local.C03
import Count25.Local.C04
import Count25.Local.C05
import Count25.Local.C07
import Count25.Local.C08
import Count25.Local.C11

/-! # Exact upper bound and equality for the levels (1, 3, 2) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l132 : Fin 6 → ℕ := fun i ↦ ([0, 1, 1, 1, 2, 2] : List ℕ).get i

def full132 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 4000000 in
theorem band_132 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) :
    G ≤ graph full132 := band h _ (of_decide_eq_true rfl)

def win_132_4 : List (List (Fin 6 × Fin 6)) := [g078,g079,g081,g082,g084,g085]

set_option maxHeartbeats 4000000 in
theorem upper_132_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) (hf : G.CliqueFree 4) :
    Bound G 224 (Winners win_132_4) :=
  let R := Bound G 224 (Winners win_132_4)
  have hu := band_132 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win44 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g044 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩)
      g044_count (of_decide_eq_true rfl)
  have win45 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g045 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩)
      g045_count (of_decide_eq_true rfl)
  have win46 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g046 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩)
      g046_count (of_decide_eq_true rfl)
  have win47 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g047 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩)
      g047_count (of_decide_eq_true rfl)
  have win48 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g048 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩)
      g048_count (of_decide_eq_true rfl)
  have win49 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g049 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩)
      g049_count (of_decide_eq_true rfl)
  have win50 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g050 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩)
      g050_count (of_decide_eq_true rfl)
  have win51 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g051 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩)
      g051_count (of_decide_eq_true rfl)
  have win52 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g052 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩)
      g052_count (of_decide_eq_true rfl)
  have win53 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g053 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩)
      g053_count (of_decide_eq_true rfl)
  have win54 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g054 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩)
      g054_count (of_decide_eq_true rfl)
  have win55 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g055 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩)
      g055_count (of_decide_eq_true rfl)
  have win56 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    lower (mask hu g056 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩)
      g056_count (of_decide_eq_true rfl)
  have win77 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g077 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩)
      g077_count (of_decide_eq_true rfl)
  have win78 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g078 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩)
      g078_count (of_decide_eq_true rfl) ⟨g078, of_decide_eq_true rfl, rfl⟩
  have win79 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g079 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩)
      g079_count (of_decide_eq_true rfl) ⟨g079, of_decide_eq_true rfl, rfl⟩
  have win80 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g080 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩)
      g080_count (of_decide_eq_true rfl)
  have win81 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
    tie (mask hu g081 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩)
      g081_count (of_decide_eq_true rfl) ⟨g081, of_decide_eq_true rfl, rfl⟩
  have win82 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    tie (mask hu g082 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩)
      g082_count (of_decide_eq_true rfl) ⟨g082, of_decide_eq_true rfl, rfl⟩
  have win83 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g083 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩)
      g083_count (of_decide_eq_true rfl)
  have win84 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
    tie (mask hu g084 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩)
      g084_count (of_decide_eq_true rfl) ⟨g084, of_decide_eq_true rfl, rfl⟩
  have win85 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
    tie (mask hu g085 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩)
      g085_count (of_decide_eq_true rfl) ⟨g085, of_decide_eq_true rfl, rfl⟩
  have fork5
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) : R :=
    fork5
      (fun m7 ↦ win56 m3 m4 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win80 m4 m12)
  have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win79 m5 m7)
      (fun m8 ↦ win55 m3 m5 m8)
      (fun m9 ↦ win54 m3 m5 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win78 m6 m7)
      (fun m8 ↦ win53 m3 m6 m8)
      (fun m9 ↦ win52 m3 m6 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have fork4
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split3 (m3 : ¬G.Adj 1 2) : R :=
    fork4
      (fun m4 ↦ split0 m3 m4)
      (fun m5 ↦ split1 m3 m5)
      (fun m6 ↦ split2 m3 m6)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win79 m5 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win51 m4 m5 m10)
      (fun m11 ↦ win50 m4 m5 m11)
      (fun m12 ↦ win80 m4 m12)
  have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win78 m6 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win49 m4 m6 m10)
      (fun m11 ↦ win48 m4 m6 m11)
      (fun m12 ↦ win80 m4 m12)
  have fork3
      (c3 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split6 (m4 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m3 ↦ split0 m3 m4)
      (fun m5 ↦ split4 m4 m5)
      (fun m6 ↦ split5 m4 m6)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m12 ↦ win80 m4 m12)
  have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork4
      (fun m4 ↦ win56 m3 m4 m7)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win77 m7 m12)
  have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork4
      (fun m4 ↦ win82 m4 m8)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win47 m7 m8 m10)
      (fun m11 ↦ win46 m7 m8 m11)
      (fun m12 ↦ win77 m7 m12)
  have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
    fork4
      (fun m4 ↦ win81 m4 m9)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win45 m7 m9 m10)
      (fun m11 ↦ win44 m7 m9 m11)
      (fun m12 ↦ win77 m7 m12)
  have split10 (m7 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ split7 m3 m7)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m8 ↦ split8 m7 m8)
      (fun m9 ↦ split9 m7 m9)
      (fun m12 ↦ win77 m7 m12)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c7 : (¬G.Adj 2 3) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split11 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ split3 m3)
      (fun m4 ↦ split6 m4)
      (fun m7 ↦ split10 m7)
  split11

theorem values_132_4 : AllCount 224 win_132_4 :=
  ⟨g078_count, g079_count, g081_count, g082_count, g084_count, g085_count, trivial⟩

def win_132_5 : List (List (Fin 6 × Fin 6)) := [g129,g132,g133]

set_option maxHeartbeats 4000000 in
theorem upper_132_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) (hf : G.CliqueFree 5) :
    Bound G 360 (Winners win_132_5) :=
  let R := Bound G 360 (Winners win_132_5)
  have hu := band_132 G h
  have win124 (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g124 [(4,5)] rfl ⟨m12,trivial⟩)
      g124_count (of_decide_eq_true rfl)
  have win125 (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g125 [(3,5)] rfl ⟨m11,trivial⟩)
      g125_count (of_decide_eq_true rfl)
  have win126 (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g126 [(3,4)] rfl ⟨m10,trivial⟩)
      g126_count (of_decide_eq_true rfl)
  have win127 (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g127 [(2,5)] rfl ⟨m9,trivial⟩)
      g127_count (of_decide_eq_true rfl)
  have win128 (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g128 [(2,4)] rfl ⟨m8,trivial⟩)
      g128_count (of_decide_eq_true rfl)
  have win129 (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g129 [(2,3)] rfl ⟨m7,trivial⟩)
      g129_count (of_decide_eq_true rfl) ⟨g129, of_decide_eq_true rfl, rfl⟩
  have win130 (m6 : ¬G.Adj 1 5) : R :=
    lower (mask hu g130 [(1,5)] rfl ⟨m6,trivial⟩)
      g130_count (of_decide_eq_true rfl)
  have win131 (m5 : ¬G.Adj 1 4) : R :=
    lower (mask hu g131 [(1,4)] rfl ⟨m5,trivial⟩)
      g131_count (of_decide_eq_true rfl)
  have win132 (m4 : ¬G.Adj 1 3) : R :=
    tie (mask hu g132 [(1,3)] rfl ⟨m4,trivial⟩)
      g132_count (of_decide_eq_true rfl) ⟨g132, of_decide_eq_true rfl, rfl⟩
  have win133 (m3 : ¬G.Adj 1 2) : R :=
    tie (mask hu g133 [(1,2)] rfl ⟨m3,trivial⟩)
      g133_count (of_decide_eq_true rfl) ⟨g133, of_decide_eq_true rfl, rfl⟩
  have fork0
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m3 ↦ win133 m3)
      (fun m4 ↦ win132 m4)
      (fun m5 ↦ win131 m5)
      (fun m6 ↦ win130 m6)
      (fun m7 ↦ win129 m7)
      (fun m8 ↦ win128 m8)
      (fun m9 ↦ win127 m9)
      (fun m10 ↦ win126 m10)
      (fun m11 ↦ win125 m11)
      (fun m12 ↦ win124 m12)
  split0

theorem values_132_5 : AllCount 360 win_132_5 :=
  ⟨g129_count, g132_count, g133_count, trivial⟩

def win_132_6 : List (List (Fin 6 × Fin 6)) := [g186]

set_option maxHeartbeats 4000000 in
theorem upper_132_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) :
    Bound G 540 (Winners win_132_6) :=
  let R := Bound G 540 (Winners win_132_6)
  have hu := band_132 G h
  have win186 : R :=
    tie (mask hu g186 [] rfl trivial)
      g186_count (of_decide_eq_true rfl) ⟨g186, of_decide_eq_true rfl, rfl⟩
  win186

theorem values_132_6 : AllCount 540 win_132_6 :=
  ⟨g186_count, trivial⟩

end Count25.Local
