import Count25.Cover
import Count25.Local.C08
import Count25.Local.C09
import Count25.Local.C11
import Count25.Local.C12
import Count25.Local.C14
import Count25.Local.C15

/-! # Exact upper bound and equality for the levels (1, 3, 2, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l1321 : Fin 7 → ℕ := fun i ↦ ([0, 1, 1, 1, 2, 2, 3] : List ℕ).get i

def full1321 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 4000000 in
theorem band_1321 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) :
    G ≤ graph full1321 := band h _ (of_decide_eq_true rfl)

def win_1321_4 : List (List (Fin 7 × Fin 7)) := [g187,g190,g193]

set_option maxHeartbeats 4000000 in
theorem upper_1321_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) (hf : G.CliqueFree 4) :
    Bound G 576 (Winners win_1321_4) :=
  let R := Bound G 576 (Winners win_1321_4)
  have hu := band_1321 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win135 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g135 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩)
      g135_count (of_decide_eq_true rfl)
  have win136 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g136 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩)
      g136_count (of_decide_eq_true rfl)
  have win137 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g137 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩)
      g137_count (of_decide_eq_true rfl)
  have win138 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g138 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩)
      g138_count (of_decide_eq_true rfl)
  have win139 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g139 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩)
      g139_count (of_decide_eq_true rfl)
  have win140 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g140 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩)
      g140_count (of_decide_eq_true rfl)
  have win141 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g141 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩)
      g141_count (of_decide_eq_true rfl)
  have win142 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g142 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩)
      g142_count (of_decide_eq_true rfl)
  have win143 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g143 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩)
      g143_count (of_decide_eq_true rfl)
  have win144 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g144 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩)
      g144_count (of_decide_eq_true rfl)
  have win145 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g145 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩)
      g145_count (of_decide_eq_true rfl)
  have win146 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g146 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩)
      g146_count (of_decide_eq_true rfl)
  have win147 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    lower (mask hu g147 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩)
      g147_count (of_decide_eq_true rfl)
  have win187 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g187 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩)
      g187_count (of_decide_eq_true rfl) ⟨g187, of_decide_eq_true rfl, rfl⟩
  have win188 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
    lower (mask hu g188 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩)
      g188_count (of_decide_eq_true rfl)
  have win189 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    lower (mask hu g189 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩)
      g189_count (of_decide_eq_true rfl)
  have win190 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g190 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩)
      g190_count (of_decide_eq_true rfl) ⟨g190, of_decide_eq_true rfl, rfl⟩
  have win191 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g191 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩)
      g191_count (of_decide_eq_true rfl)
  have win192 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g192 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩)
      g192_count (of_decide_eq_true rfl)
  have win193 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g193 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩)
      g193_count (of_decide_eq_true rfl) ⟨g193, of_decide_eq_true rfl, rfl⟩
  have win194 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g194 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩)
      g194_count (of_decide_eq_true rfl)
  have win195 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g195 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩)
      g195_count (of_decide_eq_true rfl)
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
      (fun m7 ↦ win147 m3 m4 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win190 m4 m12)
  have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win189 m5 m7)
      (fun m8 ↦ win146 m3 m5 m8)
      (fun m9 ↦ win145 m3 m5 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
  have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win188 m6 m7)
      (fun m8 ↦ win144 m3 m6 m8)
      (fun m9 ↦ win143 m3 m6 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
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
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
  have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win189 m5 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win142 m4 m5 m10)
      (fun m11 ↦ win141 m4 m5 m11)
      (fun m12 ↦ win190 m4 m12)
  have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win188 m6 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win140 m4 m6 m10)
      (fun m11 ↦ win139 m4 m6 m11)
      (fun m12 ↦ win190 m4 m12)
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
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m12 ↦ win190 m4 m12)
  have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork4
      (fun m4 ↦ win147 m3 m4 m7)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win187 m7 m12)
  have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork4
      (fun m4 ↦ win192 m4 m8)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win138 m7 m8 m10)
      (fun m11 ↦ win137 m7 m8 m11)
      (fun m12 ↦ win187 m7 m12)
  have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
    fork4
      (fun m4 ↦ win191 m4 m9)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win136 m7 m9 m10)
      (fun m11 ↦ win135 m7 m9 m11)
      (fun m12 ↦ win187 m7 m12)
  have split10 (m7 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ split7 m3 m7)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m8 ↦ split8 m7 m8)
      (fun m9 ↦ split9 m7 m9)
      (fun m12 ↦ win187 m7 m12)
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

theorem values_1321_4 : AllCount 576 win_1321_4 :=
  ⟨g187_count, g190_count, g193_count, trivial⟩

def win_1321_5 : List (List (Fin 7 × Fin 7)) := [g232,g237,g240,g241]

set_option maxHeartbeats 4000000 in
theorem upper_1321_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) (hf : G.CliqueFree 5) :
    Bound G 864 (Winners win_1321_5) :=
  let R := Bound G 864 (Winners win_1321_5)
  have hu := band_1321 G h
  have win232 (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g232 [(4,5)] rfl ⟨m12,trivial⟩)
      g232_count (of_decide_eq_true rfl) ⟨g232, of_decide_eq_true rfl, rfl⟩
  have win233 (m11 : ¬G.Adj 3 5) : R :=
    lower (mask hu g233 [(3,5)] rfl ⟨m11,trivial⟩)
      g233_count (of_decide_eq_true rfl)
  have win234 (m10 : ¬G.Adj 3 4) : R :=
    lower (mask hu g234 [(3,4)] rfl ⟨m10,trivial⟩)
      g234_count (of_decide_eq_true rfl)
  have win235 (m9 : ¬G.Adj 2 5) : R :=
    lower (mask hu g235 [(2,5)] rfl ⟨m9,trivial⟩)
      g235_count (of_decide_eq_true rfl)
  have win236 (m8 : ¬G.Adj 2 4) : R :=
    lower (mask hu g236 [(2,4)] rfl ⟨m8,trivial⟩)
      g236_count (of_decide_eq_true rfl)
  have win237 (m7 : ¬G.Adj 2 3) : R :=
    tie (mask hu g237 [(2,3)] rfl ⟨m7,trivial⟩)
      g237_count (of_decide_eq_true rfl) ⟨g237, of_decide_eq_true rfl, rfl⟩
  have win238 (m6 : ¬G.Adj 1 5) : R :=
    lower (mask hu g238 [(1,5)] rfl ⟨m6,trivial⟩)
      g238_count (of_decide_eq_true rfl)
  have win239 (m5 : ¬G.Adj 1 4) : R :=
    lower (mask hu g239 [(1,4)] rfl ⟨m5,trivial⟩)
      g239_count (of_decide_eq_true rfl)
  have win240 (m4 : ¬G.Adj 1 3) : R :=
    tie (mask hu g240 [(1,3)] rfl ⟨m4,trivial⟩)
      g240_count (of_decide_eq_true rfl) ⟨g240, of_decide_eq_true rfl, rfl⟩
  have win241 (m3 : ¬G.Adj 1 2) : R :=
    tie (mask hu g241 [(1,2)] rfl ⟨m3,trivial⟩)
      g241_count (of_decide_eq_true rfl) ⟨g241, of_decide_eq_true rfl, rfl⟩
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
      (fun m3 ↦ win241 m3)
      (fun m4 ↦ win240 m4)
      (fun m5 ↦ win239 m5)
      (fun m6 ↦ win238 m6)
      (fun m7 ↦ win237 m7)
      (fun m8 ↦ win236 m8)
      (fun m9 ↦ win235 m9)
      (fun m10 ↦ win234 m10)
      (fun m11 ↦ win233 m11)
      (fun m12 ↦ win232 m12)
  split0

theorem values_1321_5 : AllCount 864 win_1321_5 :=
  ⟨g232_count, g237_count, g240_count, g241_count, trivial⟩

def win_1321_6 : List (List (Fin 7 × Fin 7)) := [g253]

set_option maxHeartbeats 4000000 in
theorem upper_1321_6 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) :
    Bound G 1296 (Winners win_1321_6) :=
  let R := Bound G 1296 (Winners win_1321_6)
  have hu := band_1321 G h
  have win253 : R :=
    tie (mask hu g253 [] rfl trivial)
      g253_count (of_decide_eq_true rfl) ⟨g253, of_decide_eq_true rfl, rfl⟩
  win253

theorem values_1321_6 : AllCount 1296 win_1321_6 :=
  ⟨g253_count, trivial⟩

end Count25.Local
