import Count25.Cover
import Count25.Local.C04
import Count25.Local.C07
import Count25.Local.C11
import Count25.Local.C14

/-! # Exact upper bound and equality for the levels (1, 4, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l141 : Fin 6 → ℕ := fun i ↦ ([0, 1, 1, 1, 1, 2] : List ℕ).get i

def full141 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 4000000 in
theorem band_141 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) :
    G ≤ graph full141 := band h _ (of_decide_eq_true rfl)

def win_141_4 : List (List (Fin 6 × Fin 6)) := [g121,g122,g123]

set_option maxHeartbeats 4000000 in
theorem upper_141_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) (hf : G.CliqueFree 4) :
    Bound G 384 (Winners win_141_4) :=
  let R := Bound G 384 (Winners win_141_4)
  have hu := band_141 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win73 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 4) : R :=
    lower (mask hu g073 [(2,3),(2,4),(3,4)] rfl ⟨m8,m9,m11,trivial⟩)
      g073_count (of_decide_eq_true rfl)
  have win74 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 4) : R :=
    lower (mask hu g074 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m11,trivial⟩)
      g074_count (of_decide_eq_true rfl)
  have win75 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 4) : R :=
    lower (mask hu g075 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m9,trivial⟩)
      g075_count (of_decide_eq_true rfl)
  have win76 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 3) : R :=
    lower (mask hu g076 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m8,trivial⟩)
      g076_count (of_decide_eq_true rfl)
  have win121 (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 3) : R :=
    tie (mask hu g121 [(1,4),(2,3)] rfl ⟨m6,m8,trivial⟩)
      g121_count (of_decide_eq_true rfl) ⟨g121, of_decide_eq_true rfl, rfl⟩
  have win122 (m5 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 4) : R :=
    tie (mask hu g122 [(1,3),(2,4)] rfl ⟨m5,m9,trivial⟩)
      g122_count (of_decide_eq_true rfl) ⟨g122, of_decide_eq_true rfl, rfl⟩
  have win123 (m4 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 4) : R :=
    tie (mask hu g123 [(1,2),(3,4)] rfl ⟨m4,m11,trivial⟩)
      g123_count (of_decide_eq_true rfl) ⟨g123, of_decide_eq_true rfl, rfl⟩
  have fork3
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c8 : (¬G.Adj 2 3) → R)
      (c9 : (¬G.Adj 2 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win76 m4 m5 m8)
      (fun m9 ↦ win122 m5 m9)
      (fun m11 ↦ win123 m4 m11)
  have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win121 m6 m8)
      (fun m9 ↦ win75 m4 m6 m9)
      (fun m11 ↦ win123 m4 m11)
  have fork2
      (c0 : (¬G.Adj 0 1) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split2 (m4 : ¬G.Adj 1 2) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ split0 m4 m5)
      (fun m6 ↦ split1 m4 m6)
      (fun m11 ↦ win123 m4 m11)
  have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win121 m6 m8)
      (fun m9 ↦ win122 m5 m9)
      (fun m11 ↦ win74 m5 m6 m11)
  have fork1
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c9 : (¬G.Adj 2 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split4 (m5 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split0 m4 m5)
      (fun m6 ↦ split3 m5 m6)
      (fun m9 ↦ win122 m5 m9)
  have split5 (m4 : ¬G.Adj 1 2) (m8 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win76 m4 m5 m8)
      (fun m6 ↦ win121 m6 m8)
      (fun m11 ↦ win123 m4 m11)
  have split6 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win122 m5 m9)
      (fun m6 ↦ win121 m6 m8)
      (fun m11 ↦ win73 m8 m9 m11)
  have split7 (m8 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split5 m4 m8)
      (fun m6 ↦ win121 m6 m8)
      (fun m9 ↦ split6 m8 m9)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c8 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split8 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split4 m5)
      (fun m8 ↦ split7 m8)
  split8

theorem values_141_4 : AllCount 384 win_141_4 :=
  ⟨g121_count, g122_count, g123_count, trivial⟩

def win_141_5 : List (List (Fin 6 × Fin 6)) := [g180,g181,g182,g183,g184,g185]

set_option maxHeartbeats 4000000 in
theorem upper_141_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) (hf : G.CliqueFree 5) :
    Bound G 576 (Winners win_141_5) :=
  let R := Bound G 576 (Winners win_141_5)
  have hu := band_141 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win180 (m11 : ¬G.Adj 3 4) : R :=
    tie (mask hu g180 [(3,4)] rfl ⟨m11,trivial⟩)
      g180_count (of_decide_eq_true rfl) ⟨g180, of_decide_eq_true rfl, rfl⟩
  have win181 (m9 : ¬G.Adj 2 4) : R :=
    tie (mask hu g181 [(2,4)] rfl ⟨m9,trivial⟩)
      g181_count (of_decide_eq_true rfl) ⟨g181, of_decide_eq_true rfl, rfl⟩
  have win182 (m8 : ¬G.Adj 2 3) : R :=
    tie (mask hu g182 [(2,3)] rfl ⟨m8,trivial⟩)
      g182_count (of_decide_eq_true rfl) ⟨g182, of_decide_eq_true rfl, rfl⟩
  have win183 (m6 : ¬G.Adj 1 4) : R :=
    tie (mask hu g183 [(1,4)] rfl ⟨m6,trivial⟩)
      g183_count (of_decide_eq_true rfl) ⟨g183, of_decide_eq_true rfl, rfl⟩
  have win184 (m5 : ¬G.Adj 1 3) : R :=
    tie (mask hu g184 [(1,3)] rfl ⟨m5,trivial⟩)
      g184_count (of_decide_eq_true rfl) ⟨g184, of_decide_eq_true rfl, rfl⟩
  have win185 (m4 : ¬G.Adj 1 2) : R :=
    tie (mask hu g185 [(1,2)] rfl ⟨m4,trivial⟩)
      g185_count (of_decide_eq_true rfl) ⟨g185, of_decide_eq_true rfl, rfl⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c8 : (¬G.Adj 2 3) → R)
      (c9 : (¬G.Adj 2 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ win185 m4)
      (fun m5 ↦ win184 m5)
      (fun m6 ↦ win183 m6)
      (fun m8 ↦ win182 m8)
      (fun m9 ↦ win181 m9)
      (fun m11 ↦ win180 m11)
  split0

theorem values_141_5 : AllCount 576 win_141_5 :=
  ⟨g180_count, g181_count, g182_count, g183_count, g184_count, g185_count, trivial⟩

def win_141_6 : List (List (Fin 6 × Fin 6)) := [g231]

set_option maxHeartbeats 4000000 in
theorem upper_141_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) :
    Bound G 864 (Winners win_141_6) :=
  let R := Bound G 864 (Winners win_141_6)
  have hu := band_141 G h
  have win231 : R :=
    tie (mask hu g231 [] rfl trivial)
      g231_count (of_decide_eq_true rfl) ⟨g231, of_decide_eq_true rfl, rfl⟩
  win231

theorem values_141_6 : AllCount 864 win_141_6 :=
  ⟨g231_count, trivial⟩

end Count25.Local
