import Count25.Cover
import Count25.Local.C12
import Count25.Local.C13
import Count25.Local.C14
import Count25.Local.C15

/-! # Exact upper bound and equality for the levels (1, 2, 2, 2, 1) -/

namespace Count25.Local
open Count25.TreeDP Count25.Cover SimpleGraph

def l12221 : Fin 8 → ℕ := fun i ↦ ([0, 1, 1, 2, 2, 3, 3, 4] : List ℕ).get i

def full12221 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]

set_option maxHeartbeats 4000000 in
theorem band_12221 (G : SimpleGraph (Fin 8)) (h : Layered G 0 l12221) :
    G ≤ graph full12221 := band h _ (of_decide_eq_true rfl)

def win_12221_4 : List (List (Fin 8 × Fin 8)) := [g252]

set_option maxHeartbeats 4000000 in
theorem upper_12221_4 (G : SimpleGraph (Fin 8)) (h : Layered G 0 l12221) (hf : G.CliqueFree 4) :
    Bound G 800 (Winners win_12221_4) :=
  let R := Bound G 800 (Winners win_12221_4)
  have hu := band_12221 G h
  have win206 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g206 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩)
      g206_count (of_decide_eq_true rfl)
  have win207 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g207 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩)
      g207_count (of_decide_eq_true rfl)
  have win208 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g208 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩)
      g208_count (of_decide_eq_true rfl)
  have win209 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g209 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩)
      g209_count (of_decide_eq_true rfl)
  have win210 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g210 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩)
      g210_count (of_decide_eq_true rfl)
  have win211 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g211 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩)
      g211_count (of_decide_eq_true rfl)
  have win212 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g212 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩)
      g212_count (of_decide_eq_true rfl)
  have win213 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g213 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩)
      g213_count (of_decide_eq_true rfl)
  have win214 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g214 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩)
      g214_count (of_decide_eq_true rfl)
  have win215 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g215 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩)
      g215_count (of_decide_eq_true rfl)
  have win216 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g216 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩)
      g216_count (of_decide_eq_true rfl)
  have win217 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g217 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩)
      g217_count (of_decide_eq_true rfl)
  have win218 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g218 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩)
      g218_count (of_decide_eq_true rfl)
  have win219 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g219 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩)
      g219_count (of_decide_eq_true rfl)
  have win220 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g220 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩)
      g220_count (of_decide_eq_true rfl)
  have win221 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g221 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩)
      g221_count (of_decide_eq_true rfl)
  have win222 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g222 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩)
      g222_count (of_decide_eq_true rfl)
  have win223 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g223 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩)
      g223_count (of_decide_eq_true rfl)
  have win224 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g224 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩)
      g224_count (of_decide_eq_true rfl)
  have win225 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g225 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩)
      g225_count (of_decide_eq_true rfl)
  have win226 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
    lower (mask hu g226 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩)
      g226_count (of_decide_eq_true rfl)
  have win227 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
    lower (mask hu g227 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩)
      g227_count (of_decide_eq_true rfl)
  have win228 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
    lower (mask hu g228 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩)
      g228_count (of_decide_eq_true rfl)
  have win229 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
    lower (mask hu g229 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩)
      g229_count (of_decide_eq_true rfl)
  have win230 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
    lower (mask hu g230 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩)
      g230_count (of_decide_eq_true rfl)
  have win252 (m7 : ¬G.Adj 3 4) : R :=
    tie (mask hu g252 [(3,4)] rfl ⟨m7,trivial⟩)
      g252_count (of_decide_eq_true rfl) ⟨g252, of_decide_eq_true rfl, rfl⟩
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
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win230 m2 m8)
      (fun m9 ↦ win229 m2 m9)
      (fun m10 ↦ win228 m2 m10)
      (fun m11 ↦ win227 m2 m11)
      (fun m12 ↦ win226 m2 m12)
  have split1 (m3 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win225 m3 m8)
      (fun m9 ↦ win224 m3 m9)
      (fun m10 ↦ win223 m3 m10)
      (fun m11 ↦ win222 m3 m11)
      (fun m12 ↦ win221 m3 m12)
  have split2 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win220 m4 m8)
      (fun m9 ↦ win219 m4 m9)
      (fun m10 ↦ win218 m4 m10)
      (fun m11 ↦ win217 m4 m11)
      (fun m12 ↦ win216 m4 m12)
  have split3 (m5 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win215 m5 m8)
      (fun m9 ↦ win214 m5 m9)
      (fun m10 ↦ win213 m5 m10)
      (fun m11 ↦ win212 m5 m11)
      (fun m12 ↦ win211 m5 m12)
  have split4 (m6 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win210 m6 m8)
      (fun m9 ↦ win209 m6 m9)
      (fun m10 ↦ win208 m6 m10)
      (fun m11 ↦ win207 m6 m11)
      (fun m12 ↦ win206 m6 m12)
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
      (fun m7 ↦ win252 m7)
  split5

theorem values_12221_4 : AllCount 800 win_12221_4 :=
  ⟨g252_count, trivial⟩

def win_12221_5 : List (List (Fin 8 × Fin 8)) := [g255]

set_option maxHeartbeats 4000000 in
theorem upper_12221_5 (G : SimpleGraph (Fin 8)) (h : Layered G 0 l12221) :
    Bound G 1200 (Winners win_12221_5) :=
  let R := Bound G 1200 (Winners win_12221_5)
  have hu := band_12221 G h
  have win255 : R :=
    tie (mask hu g255 [] rfl trivial)
      g255_count (of_decide_eq_true rfl) ⟨g255, of_decide_eq_true rfl, rfl⟩
  win255

theorem values_12221_5 : AllCount 1200 win_12221_5 :=
  ⟨g255_count, trivial⟩

end Count25.Local
