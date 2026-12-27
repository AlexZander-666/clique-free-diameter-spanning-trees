import Count25.Cover
import Count25.Local.C00
import Count25.Local.C01
import Count25.Local.C02

/-! # Exact upper bound and equality for the levels (1, 4) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l14 : Fin 5 → ℕ := fun i ↦ ([0, 1, 1, 1, 1] : List ℕ).get i

def full14 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

set_option maxHeartbeats 4000000 in
theorem band_14 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) :
    G ≤ graph full14 := band h _ (of_decide_eq_true rfl)

def win_14_4 : List (List (Fin 5 × Fin 5)) := [g016,g017,g018]

set_option maxHeartbeats 4000000 in
theorem upper_14_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) (hf : G.CliqueFree 4) :
    Bound G 45 (Winners win_14_4) :=
  let R := Bound G 45 (Winners win_14_4)
  have hu := band_14 G h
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
  have win6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g006 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m9,trivial⟩)
      g006_count (of_decide_eq_true rfl)
  have win7 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g007 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m9,trivial⟩)
      g007_count (of_decide_eq_true rfl)
  have win8 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g008 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m8,trivial⟩)
      g008_count (of_decide_eq_true rfl)
  have win9 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    lower (mask hu g009 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m7,trivial⟩)
      g009_count (of_decide_eq_true rfl)
  have win16 (m6 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g016 [(1,4),(2,3)] rfl ⟨m6,m7,trivial⟩)
      g016_count (of_decide_eq_true rfl) ⟨g016, of_decide_eq_true rfl, rfl⟩
  have win17 (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    tie (mask hu g017 [(1,3),(2,4)] rfl ⟨m5,m8,trivial⟩)
      g017_count (of_decide_eq_true rfl) ⟨g017, of_decide_eq_true rfl, rfl⟩
  have win18 (m4 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    tie (mask hu g018 [(1,2),(3,4)] rfl ⟨m4,m9,trivial⟩)
      g018_count (of_decide_eq_true rfl) ⟨g018, of_decide_eq_true rfl, rfl⟩
  have fork3
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win9 m4 m5 m7)
      (fun m8 ↦ win17 m5 m8)
      (fun m9 ↦ win18 m4 m9)
  have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win16 m6 m7)
      (fun m8 ↦ win8 m4 m6 m8)
      (fun m9 ↦ win18 m4 m9)
  have fork2
      (c0 : (¬G.Adj 0 1) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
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
      (fun m9 ↦ win18 m4 m9)
  have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win16 m6 m7)
      (fun m8 ↦ win17 m5 m8)
      (fun m9 ↦ win7 m5 m6 m9)
  have fork1
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c8 : (¬G.Adj 2 4) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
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
      (fun m8 ↦ win17 m5 m8)
  have split5 (m4 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win9 m4 m5 m7)
      (fun m6 ↦ win16 m6 m7)
      (fun m9 ↦ win18 m4 m9)
  have split6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win17 m5 m8)
      (fun m6 ↦ win16 m6 m7)
      (fun m9 ↦ win6 m7 m8 m9)
  have split7 (m7 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split5 m4 m7)
      (fun m6 ↦ win16 m6 m7)
      (fun m8 ↦ split6 m7 m8)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c7 : (¬G.Adj 2 3) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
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
      (fun m7 ↦ split7 m7)
  split8

theorem values_14_4 : AllCount 45 win_14_4 :=
  ⟨g016_count, g017_count, g018_count, trivial⟩

def win_14_5 : List (List (Fin 5 × Fin 5)) := [g023,g024,g025,g026,g027,g028]

set_option maxHeartbeats 4000000 in
theorem upper_14_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) (hf : G.CliqueFree 5) :
    Bound G 75 (Winners win_14_5) :=
  let R := Bound G 75 (Winners win_14_5)
  have hu := band_14 G h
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
  have win23 (m9 : ¬G.Adj 3 4) : R :=
    tie (mask hu g023 [(3,4)] rfl ⟨m9,trivial⟩)
      g023_count (of_decide_eq_true rfl) ⟨g023, of_decide_eq_true rfl, rfl⟩
  have win24 (m8 : ¬G.Adj 2 4) : R :=
    tie (mask hu g024 [(2,4)] rfl ⟨m8,trivial⟩)
      g024_count (of_decide_eq_true rfl) ⟨g024, of_decide_eq_true rfl, rfl⟩
  have win25 (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g025 [(2,3)] rfl ⟨m7,trivial⟩)
      g025_count (of_decide_eq_true rfl) ⟨g025, of_decide_eq_true rfl, rfl⟩
  have win26 (m6 : ¬G.Adj 1 4) : R :=
    tie (mask hu g026 [(1,4)] rfl ⟨m6,trivial⟩)
      g026_count (of_decide_eq_true rfl) ⟨g026, of_decide_eq_true rfl, rfl⟩
  have win27 (m5 : ¬G.Adj 1 3) : R :=
    tie (mask hu g027 [(1,3)] rfl ⟨m5,trivial⟩)
      g027_count (of_decide_eq_true rfl) ⟨g027, of_decide_eq_true rfl, rfl⟩
  have win28 (m4 : ¬G.Adj 1 2) : R :=
    tie (mask hu g028 [(1,2)] rfl ⟨m4,trivial⟩)
      g028_count (of_decide_eq_true rfl) ⟨g028, of_decide_eq_true rfl, rfl⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ win28 m4)
      (fun m5 ↦ win27 m5)
      (fun m6 ↦ win26 m6)
      (fun m7 ↦ win25 m7)
      (fun m8 ↦ win24 m8)
      (fun m9 ↦ win23 m9)
  split0

theorem values_14_5 : AllCount 75 win_14_5 :=
  ⟨g023_count, g024_count, g025_count, g026_count, g027_count, g028_count, trivial⟩

def win_14_6 : List (List (Fin 5 × Fin 5)) := [g043]

set_option maxHeartbeats 4000000 in
theorem upper_14_6 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) :
    Bound G 125 (Winners win_14_6) :=
  let R := Bound G 125 (Winners win_14_6)
  have hu := band_14 G h
  have win43 : R :=
    tie (mask hu g043 [] rfl trivial)
      g043_count (of_decide_eq_true rfl) ⟨g043, of_decide_eq_true rfl, rfl⟩
  win43

theorem values_14_6 : AllCount 125 win_14_6 :=
  ⟨g043_count, trivial⟩

end Count25.Local
