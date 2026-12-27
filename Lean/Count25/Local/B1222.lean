import Count25.Cover
import Count25.Local.C06
import Count25.Local.C07
import Count25.Local.C09
import Count25.Local.C12

/-! # Exact upper bound and equality for the levels (1, 2, 2, 2) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l1222 : Fin 7 → ℕ := fun i ↦ ([0, 1, 1, 2, 2, 3, 3] : List ℕ).get i

def full1222 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 4000000 in
theorem band_1222 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1222) :
    G ≤ graph full1222 := band h _ (of_decide_eq_true rfl)

def win_1222_4 : List (List (Fin 7 × Fin 7)) := [g152]

set_option maxHeartbeats 4000000 in
theorem upper_1222_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1222) (hf : G.CliqueFree 4) :
    Bound G 320 (Winners win_1222_4) :=
  let R := Bound G 320 (Winners win_1222_4)
  have hu := band_1222 G h
  have win96 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g096 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩)
      g096_count (of_decide_eq_true rfl)
  have win97 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g097 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩)
      g097_count (of_decide_eq_true rfl)
  have win98 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g098 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩)
      g098_count (of_decide_eq_true rfl)
  have win99 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g099 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩)
      g099_count (of_decide_eq_true rfl)
  have win100 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g100 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩)
      g100_count (of_decide_eq_true rfl)
  have win101 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g101 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩)
      g101_count (of_decide_eq_true rfl)
  have win102 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g102 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩)
      g102_count (of_decide_eq_true rfl)
  have win103 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g103 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩)
      g103_count (of_decide_eq_true rfl)
  have win104 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g104 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩)
      g104_count (of_decide_eq_true rfl)
  have win105 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g105 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩)
      g105_count (of_decide_eq_true rfl)
  have win106 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g106 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩)
      g106_count (of_decide_eq_true rfl)
  have win107 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g107 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩)
      g107_count (of_decide_eq_true rfl)
  have win108 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g108 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩)
      g108_count (of_decide_eq_true rfl)
  have win109 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g109 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩)
      g109_count (of_decide_eq_true rfl)
  have win110 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g110 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩)
      g110_count (of_decide_eq_true rfl)
  have win111 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g111 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩)
      g111_count (of_decide_eq_true rfl)
  have win112 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g112 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩)
      g112_count (of_decide_eq_true rfl)
  have win113 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g113 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩)
      g113_count (of_decide_eq_true rfl)
  have win114 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g114 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩)
      g114_count (of_decide_eq_true rfl)
  have win115 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g115 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩)
      g115_count (of_decide_eq_true rfl)
  have win116 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g116 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩)
      g116_count (of_decide_eq_true rfl)
  have win117 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g117 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩)
      g117_count (of_decide_eq_true rfl)
  have win118 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g118 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩)
      g118_count (of_decide_eq_true rfl)
  have win119 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g119 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩)
      g119_count (of_decide_eq_true rfl)
  have win120 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g120 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩)
      g120_count (of_decide_eq_true rfl)
  have win152 (m7 : ¬G.Adj 3 4) : R :=
    tie (mask hu g152 [(3,4)] rfl ⟨m7,trivial⟩)
      g152_count (of_decide_eq_true rfl) ⟨g152, of_decide_eq_true rfl, rfl⟩
  have fork1
      (c7 : (¬G.Adj 3 4) → R)
      (c8 : (¬G.Adj 3 5) → R)
      (c9 : (¬G.Adj 3 6) → R)
      (c10 : (¬G.Adj 4 5) → R)
      (c11 : (¬G.Adj 4 6) → R)
      (c12 : (¬G.Adj 5 6) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [3, 4, 5, 6] rfl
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
  have split0 (m2 : ¬G.Adj 1 2) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win120 m2 m8)
      (fun m9 ↦ win119 m2 m9)
      (fun m10 ↦ win118 m2 m10)
      (fun m11 ↦ win117 m2 m11)
      (fun m12 ↦ win116 m2 m12)
  have split1 (m3 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win115 m3 m8)
      (fun m9 ↦ win114 m3 m9)
      (fun m10 ↦ win113 m3 m10)
      (fun m11 ↦ win112 m3 m11)
      (fun m12 ↦ win111 m3 m12)
  have split2 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win110 m4 m8)
      (fun m9 ↦ win109 m4 m9)
      (fun m10 ↦ win108 m4 m10)
      (fun m11 ↦ win107 m4 m11)
      (fun m12 ↦ win106 m4 m12)
  have split3 (m5 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win105 m5 m8)
      (fun m9 ↦ win104 m5 m9)
      (fun m10 ↦ win103 m5 m10)
      (fun m11 ↦ win102 m5 m11)
      (fun m12 ↦ win101 m5 m12)
  have split4 (m6 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win100 m6 m8)
      (fun m9 ↦ win99 m6 m9)
      (fun m10 ↦ win98 m6 m10)
      (fun m11 ↦ win97 m6 m11)
      (fun m12 ↦ win96 m6 m12)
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
  have split5 : R :=
    fork0
      (fun m2 ↦ split0 m2)
      (fun m3 ↦ split1 m3)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split3 m5)
      (fun m6 ↦ split4 m6)
      (fun m7 ↦ win152 m7)
  split5

theorem values_1222_4 : AllCount 320 win_1222_4 :=
  ⟨g152_count, trivial⟩

def win_1222_5 : List (List (Fin 7 × Fin 7)) := [g200]

set_option maxHeartbeats 4000000 in
theorem upper_1222_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1222) :
    Bound G 480 (Winners win_1222_5) :=
  let R := Bound G 480 (Winners win_1222_5)
  have hu := band_1222 G h
  have win200 : R :=
    tie (mask hu g200 [] rfl trivial)
      g200_count (of_decide_eq_true rfl) ⟨g200, of_decide_eq_true rfl, rfl⟩
  win200

theorem values_1222_5 : AllCount 480 win_1222_5 :=
  ⟨g200_count, trivial⟩

end Count25.Local
