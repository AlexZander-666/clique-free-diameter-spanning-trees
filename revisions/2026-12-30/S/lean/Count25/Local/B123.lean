import Count25.Cover
import Count25.Local.C01
import Count25.Local.C02
import Count25.Local.C03
import Count25.Local.C04
import Count25.Local.C05
import Count25.Local.C08

/-! # Exact upper bound and equality for the levels (1, 2, 3) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l123 : Fin 6 → ℕ := fun i ↦ ([0, 1, 1, 2, 2, 2] : List ℕ).get i

def full123 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxHeartbeats 4000000 in
theorem band_123 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) :
    G ≤ graph full123 := band h _ (of_decide_eq_true rfl)

def win_123_4 : List (List (Fin 6 × Fin 6)) := [g070,g071,g072]

set_option maxHeartbeats 4000000 in
theorem upper_123_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) (hf : G.CliqueFree 4) :
    Bound G 120 (Winners win_123_4) :=
  let R := Bound G 120 (Winners win_123_4)
  have hu := band_123 G h
  have bad2 (m3 : ¬G.Adj 1 3) (m6 : ¬G.Adj 2 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(1,3),(2,3)]
      (of_decide_eq_true rfl) ⟨m3,m6,trivial⟩).elim
  have bad3 (m4 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(1,4),(2,4)]
      (of_decide_eq_true rfl) ⟨m4,m7,trivial⟩).elim
  have bad4 (m5 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 5) : R :=
    (noPrev h 5 (of_decide_eq_true rfl) [(1,5),(2,5)]
      (of_decide_eq_true rfl) ⟨m5,m8,trivial⟩).elim
  have win30 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g030 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m11,trivial⟩)
      g030_count (of_decide_eq_true rfl)
  have win31 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g031 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m11,trivial⟩)
      g031_count (of_decide_eq_true rfl)
  have win32 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g032 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩)
      g032_count (of_decide_eq_true rfl)
  have win33 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g033 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩)
      g033_count (of_decide_eq_true rfl)
  have win37 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g037 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m11,trivial⟩)
      g037_count (of_decide_eq_true rfl)
  have win39 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g039 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩)
      g039_count (of_decide_eq_true rfl)
  have win41 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g041 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩)
      g041_count (of_decide_eq_true rfl)
  have win57 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g057 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩)
      g057_count (of_decide_eq_true rfl)
  have win58 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g058 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩)
      g058_count (of_decide_eq_true rfl)
  have win59 (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g059 [(2,3),(4,5)] rfl ⟨m6,m11,trivial⟩)
      g059_count (of_decide_eq_true rfl)
  have win60 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g060 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩)
      g060_count (of_decide_eq_true rfl)
  have win62 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    lower (mask hu g062 [(1,5),(2,4)] rfl ⟨m5,m7,trivial⟩)
      g062_count (of_decide_eq_true rfl)
  have win63 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    lower (mask hu g063 [(1,5),(2,3)] rfl ⟨m5,m6,trivial⟩)
      g063_count (of_decide_eq_true rfl)
  have win64 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g064 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩)
      g064_count (of_decide_eq_true rfl)
  have win65 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    lower (mask hu g065 [(1,4),(2,5)] rfl ⟨m4,m8,trivial⟩)
      g065_count (of_decide_eq_true rfl)
  have win66 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) : R :=
    lower (mask hu g066 [(1,4),(2,3)] rfl ⟨m4,m6,trivial⟩)
      g066_count (of_decide_eq_true rfl)
  have win67 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g067 [(1,3),(4,5)] rfl ⟨m3,m11,trivial⟩)
      g067_count (of_decide_eq_true rfl)
  have win68 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) : R :=
    lower (mask hu g068 [(1,3),(2,5)] rfl ⟨m3,m8,trivial⟩)
      g068_count (of_decide_eq_true rfl)
  have win69 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) : R :=
    lower (mask hu g069 [(1,3),(2,4)] rfl ⟨m3,m7,trivial⟩)
      g069_count (of_decide_eq_true rfl)
  have win70 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 5) : R :=
    tie (mask hu g070 [(1,2),(4,5)] rfl ⟨m2,m11,trivial⟩)
      g070_count (of_decide_eq_true rfl) ⟨g070, of_decide_eq_true rfl, rfl⟩
  have win71 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
    tie (mask hu g071 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩)
      g071_count (of_decide_eq_true rfl) ⟨g071, of_decide_eq_true rfl, rfl⟩
  have win72 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    tie (mask hu g072 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩)
      g072_count (of_decide_eq_true rfl) ⟨g072, of_decide_eq_true rfl, rfl⟩
  have fork4
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m2 : ¬G.Adj 1 2) (m3 : ¬G.Adj 1 3) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win68 m3 m8)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win67 m3 m11)
  have split1 (m2 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ win66 m4 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ win65 m4 m8)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win70 m2 m11)
  have split2 (m2 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ win63 m5 m6)
      (fun m7 ↦ win62 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win70 m2 m11)
  have fork3
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split3 (m2 : ¬G.Adj 1 2) : R :=
    fork3
      (fun m3 ↦ split0 m2 m3)
      (fun m4 ↦ split1 m2 m4)
      (fun m5 ↦ split2 m2 m5)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win70 m2 m11)
  have split4 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ win65 m4 m8)
      (fun m9 ↦ win41 m3 m4 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win67 m3 m11)
  have split5 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ win62 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win39 m3 m5 m10)
      (fun m11 ↦ win67 m3 m11)
  have fork2
      (c2 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split6 (m3 : ¬G.Adj 1 3) : R :=
    fork2
      (fun m2 ↦ split0 m2 m3)
      (fun m4 ↦ split4 m3 m4)
      (fun m5 ↦ split5 m3 m5)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win68 m3 m8)
      (fun m11 ↦ win67 m3 m11)
  have split7 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ win63 m5 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win37 m4 m5 m11)
  have fork1
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split8 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m2 ↦ split1 m2 m4)
      (fun m3 ↦ split4 m3 m4)
      (fun m5 ↦ split7 m4 m5)
      (fun m6 ↦ win66 m4 m6)
      (fun m8 ↦ win65 m4 m8)
      (fun m10 ↦ win64 m4 m10)
  have split9 (m2 : ¬G.Adj 1 2) (m6 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win63 m5 m6)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win59 m6 m11)
  have split10 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m9 ↦ win33 m6 m7 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win59 m6 m11)
  have split11 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ win65 m4 m8)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win57 m8 m9)
      (fun m10 ↦ win32 m6 m8 m10)
      (fun m11 ↦ win59 m6 m11)
  have split12 (m6 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m2 ↦ split9 m2 m6)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win63 m5 m6)
      (fun m7 ↦ split10 m6 m7)
      (fun m8 ↦ split11 m6 m8)
      (fun m11 ↦ win59 m6 m11)
  have split13 (m2 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ win69 m3 m7)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win70 m2 m11)
  have split14 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ win68 m3 m8)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win57 m8 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win31 m7 m8 m11)
  have split15 (m7 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m2 ↦ split13 m2 m7)
      (fun m3 ↦ win69 m3 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m6 ↦ split10 m6 m7)
      (fun m8 ↦ split14 m7 m8)
      (fun m10 ↦ win58 m7 m10)
  have split16 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win72 m2 m9)
      (fun m4 ↦ win41 m3 m4 m9)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win67 m3 m11)
  have split17 (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win72 m2 m9)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win33 m6 m7 m9)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win59 m6 m11)
  have split18 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) : R :=
    fork2
      (fun m2 ↦ win71 m2 m10)
      (fun m4 ↦ win64 m4 m10)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win58 m7 m10)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win30 m9 m10 m11)
  have split19 (m9 : ¬G.Adj 3 4) : R :=
    fork1
      (fun m2 ↦ win72 m2 m9)
      (fun m3 ↦ split16 m3 m9)
      (fun m5 ↦ win60 m5 m9)
      (fun m6 ↦ split17 m6 m9)
      (fun m8 ↦ win57 m8 m9)
      (fun m10 ↦ split18 m9 m10)
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split20 : R :=
    fork0
      (fun m2 ↦ split3 m2)
      (fun m3 ↦ split6 m3)
      (fun m4 ↦ split8 m4)
      (fun m6 ↦ split12 m6)
      (fun m7 ↦ split15 m7)
      (fun m9 ↦ split19 m9)
  split20

theorem values_123_4 : AllCount 120 win_123_4 :=
  ⟨g070_count, g071_count, g072_count, trivial⟩

def win_123_5 : List (List (Fin 6 × Fin 6)) := [g095]

set_option maxHeartbeats 4000000 in
theorem upper_123_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) (hf : G.CliqueFree 5) :
    Bound G 200 (Winners win_123_5) :=
  let R := Bound G 200 (Winners win_123_5)
  have hu := band_123 G h
  have win86 (m11 : ¬G.Adj 4 5) : R :=
    lower (mask hu g086 [(4,5)] rfl ⟨m11,trivial⟩)
      g086_count (of_decide_eq_true rfl)
  have win87 (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g087 [(3,5)] rfl ⟨m10,trivial⟩)
      g087_count (of_decide_eq_true rfl)
  have win88 (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g088 [(3,4)] rfl ⟨m9,trivial⟩)
      g088_count (of_decide_eq_true rfl)
  have win89 (m8 : ¬G.Adj 2 5) : R :=
    lower (mask hu g089 [(2,5)] rfl ⟨m8,trivial⟩)
      g089_count (of_decide_eq_true rfl)
  have win90 (m7 : ¬G.Adj 2 4) : R :=
    lower (mask hu g090 [(2,4)] rfl ⟨m7,trivial⟩)
      g090_count (of_decide_eq_true rfl)
  have win91 (m6 : ¬G.Adj 2 3) : R :=
    lower (mask hu g091 [(2,3)] rfl ⟨m6,trivial⟩)
      g091_count (of_decide_eq_true rfl)
  have win92 (m5 : ¬G.Adj 1 5) : R :=
    lower (mask hu g092 [(1,5)] rfl ⟨m5,trivial⟩)
      g092_count (of_decide_eq_true rfl)
  have win93 (m4 : ¬G.Adj 1 4) : R :=
    lower (mask hu g093 [(1,4)] rfl ⟨m4,trivial⟩)
      g093_count (of_decide_eq_true rfl)
  have win94 (m3 : ¬G.Adj 1 3) : R :=
    lower (mask hu g094 [(1,3)] rfl ⟨m3,trivial⟩)
      g094_count (of_decide_eq_true rfl)
  have win95 (m2 : ¬G.Adj 1 2) : R :=
    tie (mask hu g095 [(1,2)] rfl ⟨m2,trivial⟩)
      g095_count (of_decide_eq_true rfl) ⟨g095, of_decide_eq_true rfl, rfl⟩
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win95 m2)
      (fun m3 ↦ win94 m3)
      (fun m4 ↦ win93 m4)
      (fun m5 ↦ win92 m5)
      (fun m6 ↦ win91 m6)
      (fun m7 ↦ win90 m7)
      (fun m8 ↦ win89 m8)
      (fun m9 ↦ win88 m9)
      (fun m10 ↦ win87 m10)
      (fun m11 ↦ win86 m11)
  split0

theorem values_123_5 : AllCount 200 win_123_5 :=
  ⟨g095_count, trivial⟩

def win_123_6 : List (List (Fin 6 × Fin 6)) := [g134]

set_option maxHeartbeats 4000000 in
theorem upper_123_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) :
    Bound G 300 (Winners win_123_6) :=
  let R := Bound G 300 (Winners win_123_6)
  have hu := band_123 G h
  have win134 : R :=
    tie (mask hu g134 [] rfl trivial)
      g134_count (of_decide_eq_true rfl) ⟨g134, of_decide_eq_true rfl, rfl⟩
  win134

theorem values_123_6 : AllCount 300 win_123_6 :=
  ⟨g134_count, trivial⟩

end Count25.Local
