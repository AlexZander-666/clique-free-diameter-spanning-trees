import Count25.Cover
import Count25.Local.C09
import Count25.Local.C10
import Count25.Local.C11
import Count25.Local.C12
import Count25.Local.C15

/-! # Exact upper bound and equality for the levels (1, 2, 3, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l1231 : Fin 7 → ℕ := fun i ↦ ([0, 1, 1, 2, 2, 2, 3] : List ℕ).get i

def full1231 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

set_option maxHeartbeats 4000000 in
theorem band_1231 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) :
    G ≤ graph full1231 := band h _ (of_decide_eq_true rfl)

def win_1231_4 : List (List (Fin 7 × Fin 7)) := [g203,g204,g205]

set_option maxHeartbeats 4000000 in
theorem upper_1231_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) (hf : G.CliqueFree 4) :
    Bound G 576 (Winners win_1231_4) :=
  let R := Bound G 576 (Winners win_1231_4)
  have hu := band_1231 G h
  have bad2 (m3 : ¬G.Adj 1 3) (m6 : ¬G.Adj 2 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(1,3),(2,3)]
      (of_decide_eq_true rfl) ⟨m3,m6,trivial⟩).elim
  have bad3 (m4 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(1,4),(2,4)]
      (of_decide_eq_true rfl) ⟨m4,m7,trivial⟩).elim
  have bad4 (m5 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 5) : R :=
    (noPrev h 5 (of_decide_eq_true rfl) [(1,5),(2,5)]
      (of_decide_eq_true rfl) ⟨m5,m8,trivial⟩).elim
  have win148 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g148 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m12,trivial⟩)
      g148_count (of_decide_eq_true rfl)
  have win149 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g149 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m12,trivial⟩)
      g149_count (of_decide_eq_true rfl)
  have win150 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g150 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩)
      g150_count (of_decide_eq_true rfl)
  have win151 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g151 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩)
      g151_count (of_decide_eq_true rfl)
  have win153 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g153 [(1,5),(2,4),(5,6)] rfl ⟨m5,m7,m14,trivial⟩)
      g153_count (of_decide_eq_true rfl)
  have win154 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g154 [(1,5),(2,4),(4,6)] rfl ⟨m5,m7,m13,trivial⟩)
      g154_count (of_decide_eq_true rfl)
  have win155 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g155 [(1,5),(2,4),(4,5)] rfl ⟨m5,m7,m12,trivial⟩)
      g155_count (of_decide_eq_true rfl)
  have win156 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g156 [(1,5),(2,4),(3,6)] rfl ⟨m5,m7,m11,trivial⟩)
      g156_count (of_decide_eq_true rfl)
  have win157 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g157 [(1,5),(2,3),(5,6)] rfl ⟨m5,m6,m14,trivial⟩)
      g157_count (of_decide_eq_true rfl)
  have win158 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g158 [(1,5),(2,3),(4,6)] rfl ⟨m5,m6,m13,trivial⟩)
      g158_count (of_decide_eq_true rfl)
  have win159 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g159 [(1,5),(2,3),(3,6)] rfl ⟨m5,m6,m11,trivial⟩)
      g159_count (of_decide_eq_true rfl)
  have win160 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g160 [(1,5),(2,3),(3,5)] rfl ⟨m5,m6,m10,trivial⟩)
      g160_count (of_decide_eq_true rfl)
  have win161 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g161 [(1,4),(2,5),(5,6)] rfl ⟨m4,m8,m14,trivial⟩)
      g161_count (of_decide_eq_true rfl)
  have win162 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g162 [(1,4),(2,5),(4,6)] rfl ⟨m4,m8,m13,trivial⟩)
      g162_count (of_decide_eq_true rfl)
  have win163 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g163 [(1,4),(2,5),(4,5)] rfl ⟨m4,m8,m12,trivial⟩)
      g163_count (of_decide_eq_true rfl)
  have win164 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g164 [(1,4),(2,5),(3,6)] rfl ⟨m4,m8,m11,trivial⟩)
      g164_count (of_decide_eq_true rfl)
  have win165 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g165 [(1,4),(2,3),(5,6)] rfl ⟨m4,m6,m14,trivial⟩)
      g165_count (of_decide_eq_true rfl)
  have win166 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g166 [(1,4),(2,3),(4,6)] rfl ⟨m4,m6,m13,trivial⟩)
      g166_count (of_decide_eq_true rfl)
  have win167 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g167 [(1,4),(2,3),(3,6)] rfl ⟨m4,m6,m11,trivial⟩)
      g167_count (of_decide_eq_true rfl)
  have win168 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g168 [(1,4),(2,3),(3,4)] rfl ⟨m4,m6,m9,trivial⟩)
      g168_count (of_decide_eq_true rfl)
  have win169 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g169 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m12,trivial⟩)
      g169_count (of_decide_eq_true rfl)
  have win170 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g170 [(1,3),(2,5),(5,6)] rfl ⟨m3,m8,m14,trivial⟩)
      g170_count (of_decide_eq_true rfl)
  have win171 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g171 [(1,3),(2,5),(4,6)] rfl ⟨m3,m8,m13,trivial⟩)
      g171_count (of_decide_eq_true rfl)
  have win172 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g172 [(1,3),(2,5),(3,6)] rfl ⟨m3,m8,m11,trivial⟩)
      g172_count (of_decide_eq_true rfl)
  have win173 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g173 [(1,3),(2,5),(3,5)] rfl ⟨m3,m8,m10,trivial⟩)
      g173_count (of_decide_eq_true rfl)
  have win174 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
    lower (mask hu g174 [(1,3),(2,4),(5,6)] rfl ⟨m3,m7,m14,trivial⟩)
      g174_count (of_decide_eq_true rfl)
  have win175 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
    lower (mask hu g175 [(1,3),(2,4),(4,6)] rfl ⟨m3,m7,m13,trivial⟩)
      g175_count (of_decide_eq_true rfl)
  have win176 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
    lower (mask hu g176 [(1,3),(2,4),(3,6)] rfl ⟨m3,m7,m11,trivial⟩)
      g176_count (of_decide_eq_true rfl)
  have win177 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g177 [(1,3),(2,4),(3,4)] rfl ⟨m3,m7,m9,trivial⟩)
      g177_count (of_decide_eq_true rfl)
  have win178 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g178 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩)
      g178_count (of_decide_eq_true rfl)
  have win179 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g179 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩)
      g179_count (of_decide_eq_true rfl)
  have win196 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g196 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩)
      g196_count (of_decide_eq_true rfl)
  have win197 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g197 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩)
      g197_count (of_decide_eq_true rfl)
  have win198 (m6 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g198 [(2,3),(4,5)] rfl ⟨m6,m12,trivial⟩)
      g198_count (of_decide_eq_true rfl)
  have win199 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
    lower (mask hu g199 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩)
      g199_count (of_decide_eq_true rfl)
  have win201 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
    lower (mask hu g201 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩)
      g201_count (of_decide_eq_true rfl)
  have win202 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    lower (mask hu g202 [(1,3),(4,5)] rfl ⟨m3,m12,trivial⟩)
      g202_count (of_decide_eq_true rfl)
  have win203 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g203 [(1,2),(4,5)] rfl ⟨m2,m12,trivial⟩)
      g203_count (of_decide_eq_true rfl) ⟨g203, of_decide_eq_true rfl, rfl⟩
  have win204 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
    tie (mask hu g204 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩)
      g204_count (of_decide_eq_true rfl) ⟨g204, of_decide_eq_true rfl, rfl⟩
  have win205 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    tie (mask hu g205 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩)
      g205_count (of_decide_eq_true rfl) ⟨g205, of_decide_eq_true rfl, rfl⟩
  have fork5
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 3 6) → R)
      (c12 : (¬G.Adj 4 5) → R)
      (c13 : (¬G.Adj 4 6) → R)
      (c14 : (¬G.Adj 5 6) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [3, 4, 5, 6] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         Classical.byContradiction (fun m ↦ no (c13 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c14 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win177 m3 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win176 m3 m7 m11)
      (fun m12 ↦ win202 m3 m12)
      (fun m13 ↦ win175 m3 m7 m13)
      (fun m14 ↦ win174 m3 m7 m14)
  have split1 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win172 m3 m8 m11)
      (fun m12 ↦ win202 m3 m12)
      (fun m13 ↦ win171 m3 m8 m13)
      (fun m14 ↦ win170 m3 m8 m14)
  have fork4
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split2 (m2 : ¬G.Adj 1 2) (m3 : ¬G.Adj 1 3) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ split0 m3 m7)
      (fun m8 ↦ split1 m3 m8)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win202 m3 m12)
  have split3 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win168 m4 m6 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m11 ↦ win167 m4 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win166 m4 m6 m13)
      (fun m14 ↦ win165 m4 m6 m14)
  have split4 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split5 (m2 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ split3 m4 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ split4 m4 m8)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win203 m2 m12)
  have split6 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win160 m5 m6 m10)
      (fun m11 ↦ win159 m5 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win158 m5 m6 m13)
      (fun m14 ↦ win157 m5 m6 m14)
  have split7 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split8 (m2 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ split6 m5 m6)
      (fun m7 ↦ split7 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win203 m2 m12)
  have fork3
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split9 (m2 : ¬G.Adj 1 2) : R :=
    fork3
      (fun m3 ↦ split2 m2 m3)
      (fun m4 ↦ split5 m2 m4)
      (fun m5 ↦ split8 m2 m5)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win203 m2 m12)
  have split10 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split11 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ split10 m3 m4 m8)
      (fun m9 ↦ win179 m3 m4 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win202 m3 m12)
  have split12 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win177 m3 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split13 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ split12 m3 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win178 m3 m5 m10)
      (fun m12 ↦ win202 m3 m12)
  have fork2
      (c2 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split14 (m3 : ¬G.Adj 1 3) : R :=
    fork2
      (fun m2 ↦ split2 m2 m3)
      (fun m4 ↦ split11 m3 m4)
      (fun m5 ↦ split13 m3 m5)
      (fun m7 ↦ split0 m3 m7)
      (fun m8 ↦ split1 m3 m8)
      (fun m12 ↦ win202 m3 m12)
  have split15 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win168 m4 m6 m9)
      (fun m10 ↦ win160 m5 m6 m10)
      (fun m11 ↦ win159 m5 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win158 m5 m6 m13)
      (fun m14 ↦ win157 m5 m6 m14)
  have split16 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ split15 m4 m5 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win169 m4 m5 m12)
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
  have split17 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m2 ↦ split5 m2 m4)
      (fun m3 ↦ split11 m3 m4)
      (fun m5 ↦ split16 m4 m5)
      (fun m6 ↦ split3 m4 m6)
      (fun m8 ↦ split4 m4 m8)
      (fun m10 ↦ win201 m4 m10)
  have split18 (m2 : ¬G.Adj 1 2) (m6 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ split3 m4 m6)
      (fun m5 ↦ split6 m5 m6)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win198 m6 m12)
  have split19 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win151 m6 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split20 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ split19 m5 m6 m7)
      (fun m9 ↦ win151 m6 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win198 m6 m12)
  have split21 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win150 m6 m8 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split22 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ split21 m4 m6 m8)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win150 m6 m8 m10)
      (fun m12 ↦ win198 m6 m12)
  have split23 (m6 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m2 ↦ split18 m2 m6)
      (fun m4 ↦ split3 m4 m6)
      (fun m5 ↦ split6 m5 m6)
      (fun m7 ↦ split20 m6 m7)
      (fun m8 ↦ split22 m6 m8)
      (fun m12 ↦ win198 m6 m12)
  have split24 (m2 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ split0 m3 m7)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ split7 m5 m7)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win203 m2 m12)
  have split25 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win172 m3 m8 m11)
      (fun m12 ↦ win149 m7 m8 m12)
      (fun m13 ↦ win171 m3 m8 m13)
      (fun m14 ↦ win170 m3 m8 m14)
  have split26 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ split25 m3 m7 m8)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win149 m7 m8 m12)
  have split27 (m7 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m2 ↦ split24 m2 m7)
      (fun m3 ↦ split0 m3 m7)
      (fun m5 ↦ split7 m5 m7)
      (fun m6 ↦ split20 m6 m7)
      (fun m8 ↦ split26 m7 m8)
      (fun m10 ↦ win197 m7 m10)
  have split28 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win205 m2 m9)
      (fun m4 ↦ win179 m3 m4 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win177 m3 m7 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win202 m3 m12)
  have split29 (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win205 m2 m9)
      (fun m4 ↦ win168 m4 m6 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win151 m6 m7 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win198 m6 m12)
  have split30 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) : R :=
    fork2
      (fun m2 ↦ win204 m2 m10)
      (fun m4 ↦ win201 m4 m10)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win197 m7 m10)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win148 m9 m10 m12)
  have split31 (m9 : ¬G.Adj 3 4) : R :=
    fork1
      (fun m2 ↦ win205 m2 m9)
      (fun m3 ↦ split28 m3 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m6 ↦ split29 m6 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m10 ↦ split30 m9 m10)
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
  have split32 : R :=
    fork0
      (fun m2 ↦ split9 m2)
      (fun m3 ↦ split14 m3)
      (fun m4 ↦ split17 m4)
      (fun m6 ↦ split23 m6)
      (fun m7 ↦ split27 m7)
      (fun m9 ↦ split31 m9)
  split32

theorem values_1231_4 : AllCount 576 win_1231_4 :=
  ⟨g203_count, g204_count, g205_count, trivial⟩

def win_1231_5 : List (List (Fin 7 × Fin 7)) := [g242,g243,g244,g251]

set_option maxHeartbeats 4000000 in
theorem upper_1231_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) (hf : G.CliqueFree 5) :
    Bound G 864 (Winners win_1231_5) :=
  let R := Bound G 864 (Winners win_1231_5)
  have hu := band_1231 G h
  have win242 (m12 : ¬G.Adj 4 5) : R :=
    tie (mask hu g242 [(4,5)] rfl ⟨m12,trivial⟩)
      g242_count (of_decide_eq_true rfl) ⟨g242, of_decide_eq_true rfl, rfl⟩
  have win243 (m10 : ¬G.Adj 3 5) : R :=
    tie (mask hu g243 [(3,5)] rfl ⟨m10,trivial⟩)
      g243_count (of_decide_eq_true rfl) ⟨g243, of_decide_eq_true rfl, rfl⟩
  have win244 (m9 : ¬G.Adj 3 4) : R :=
    tie (mask hu g244 [(3,4)] rfl ⟨m9,trivial⟩)
      g244_count (of_decide_eq_true rfl) ⟨g244, of_decide_eq_true rfl, rfl⟩
  have win245 (m8 : ¬G.Adj 2 5) : R :=
    lower (mask hu g245 [(2,5)] rfl ⟨m8,trivial⟩)
      g245_count (of_decide_eq_true rfl)
  have win246 (m7 : ¬G.Adj 2 4) : R :=
    lower (mask hu g246 [(2,4)] rfl ⟨m7,trivial⟩)
      g246_count (of_decide_eq_true rfl)
  have win247 (m6 : ¬G.Adj 2 3) : R :=
    lower (mask hu g247 [(2,3)] rfl ⟨m6,trivial⟩)
      g247_count (of_decide_eq_true rfl)
  have win248 (m5 : ¬G.Adj 1 5) : R :=
    lower (mask hu g248 [(1,5)] rfl ⟨m5,trivial⟩)
      g248_count (of_decide_eq_true rfl)
  have win249 (m4 : ¬G.Adj 1 4) : R :=
    lower (mask hu g249 [(1,4)] rfl ⟨m4,trivial⟩)
      g249_count (of_decide_eq_true rfl)
  have win250 (m3 : ¬G.Adj 1 3) : R :=
    lower (mask hu g250 [(1,3)] rfl ⟨m3,trivial⟩)
      g250_count (of_decide_eq_true rfl)
  have win251 (m2 : ¬G.Adj 1 2) : R :=
    tie (mask hu g251 [(1,2)] rfl ⟨m2,trivial⟩)
      g251_count (of_decide_eq_true rfl) ⟨g251, of_decide_eq_true rfl, rfl⟩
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
      (c12 : (¬G.Adj 4 5) → R)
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
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win251 m2)
      (fun m3 ↦ win250 m3)
      (fun m4 ↦ win249 m4)
      (fun m5 ↦ win248 m5)
      (fun m6 ↦ win247 m6)
      (fun m7 ↦ win246 m7)
      (fun m8 ↦ win245 m8)
      (fun m9 ↦ win244 m9)
      (fun m10 ↦ win243 m10)
      (fun m12 ↦ win242 m12)
  split0

theorem values_1231_5 : AllCount 864 win_1231_5 :=
  ⟨g242_count, g243_count, g244_count, g251_count, trivial⟩

def win_1231_6 : List (List (Fin 7 × Fin 7)) := [g254]

set_option maxHeartbeats 4000000 in
theorem upper_1231_6 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) :
    Bound G 1296 (Winners win_1231_6) :=
  let R := Bound G 1296 (Winners win_1231_6)
  have hu := band_1231 G h
  have win254 : R :=
    tie (mask hu g254 [] rfl trivial)
      g254_count (of_decide_eq_true rfl) ⟨g254, of_decide_eq_true rfl, rfl⟩
  win254

theorem values_1231_6 : AllCount 1296 win_1231_6 :=
  ⟨g254_count, trivial⟩

end Count25.Local
