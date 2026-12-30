import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok12221_4_g252 : Sound l12221 4 full12221 (g252,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,2,0,0,0,0,0],[0,0,0,0,0,1,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g230 : Sound l12221 4 full12221 (g230,[(1,2),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g229 : Sound l12221 4 full12221 (g229,[(1,2),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,1,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g228 : Sound l12221 4 full12221 (g228,[(1,2),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,1,0,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g227 : Sound l12221 4 full12221 (g227,[(1,2),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g226 : Sound l12221 4 full12221 (g226,[(1,2),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g225 : Sound l12221 4 full12221 (g225,[(1,3),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g224 : Sound l12221 4 full12221 (g224,[(1,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,0,1,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g223 : Sound l12221 4 full12221 (g223,[(1,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,1,0,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g222 : Sound l12221 4 full12221 (g222,[(1,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g221 : Sound l12221 4 full12221 (g221,[(1,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g220 : Sound l12221 4 full12221 (g220,[(1,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,0,0,0,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g219 : Sound l12221 4 full12221 (g219,[(1,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,0,0,0,0],[0,0,0,0,1,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g218 : Sound l12221 4 full12221 (g218,[(1,4),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,0,0,0,0],[0,0,0,1,0,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g217 : Sound l12221 4 full12221 (g217,[(1,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,0,0,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g216 : Sound l12221 4 full12221 (g216,[(1,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g215 : Sound l12221 4 full12221 (g215,[(2,3),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g214 : Sound l12221 4 full12221 (g214,[(2,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,0,0,1,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g213 : Sound l12221 4 full12221 (g213,[(2,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,0,1,0,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g212 : Sound l12221 4 full12221 (g212,[(2,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g211 : Sound l12221 4 full12221 (g211,[(2,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g210 : Sound l12221 4 full12221 (g210,[(2,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g209 : Sound l12221 4 full12221 (g209,[(2,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,0,0,1,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g208 : Sound l12221 4 full12221 (g208,[(2,4),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,0,1,0,0,2,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g207 : Sound l12221 4 full12221 (g207,[(2,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok12221_4_g206 : Sound l12221 4 full12221 (g206,[(2,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,0,1,2,0,0,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats12221_4 : List (Entry 7) := [
  (g252,[(3,4)]),
  (g230,[(1,2),(3,5)]),
  (g229,[(1,2),(3,6)]),
  (g228,[(1,2),(4,5)]),
  (g227,[(1,2),(4,6)]),
  (g226,[(1,2),(5,6)]),
  (g225,[(1,3),(3,5)]),
  (g224,[(1,3),(3,6)]),
  (g223,[(1,3),(4,5)]),
  (g222,[(1,3),(4,6)]),
  (g221,[(1,3),(5,6)]),
  (g220,[(1,4),(3,5)]),
  (g219,[(1,4),(3,6)]),
  (g218,[(1,4),(4,5)]),
  (g217,[(1,4),(4,6)]),
  (g216,[(1,4),(5,6)]),
  (g215,[(2,3),(3,5)]),
  (g214,[(2,3),(3,6)]),
  (g213,[(2,3),(4,5)]),
  (g212,[(2,3),(4,6)]),
  (g211,[(2,3),(5,6)]),
  (g210,[(2,4),(3,5)]),
  (g209,[(2,4),(3,6)]),
  (g208,[(2,4),(4,5)]),
  (g207,[(2,4),(4,6)]),
  (g206,[(2,4),(5,6)])]
theorem quality12221_4 : Quality l12221 4 full12221 cats12221_4 :=
  mkQuality (C := cats12221_4) (cons (p := Sound l12221 4 full12221) ok12221_4_g252 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g230 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g229 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g228 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g227 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g226 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g225 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g224 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g223 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g222 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g221 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g220 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g219 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g218 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g217 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g216 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g215 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g214 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g213 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g212 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g211 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g210 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g209 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g208 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g207 (
    cons (p := Sound l12221 4 full12221) ok12221_4_g206 (
    nil)))))))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops12221_4 : Tops l12221 4 (cats12221_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats12221_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_12221 G h
    have win206 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g206,of_decide_eq_true rfl,(mask hu g206 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩)⟩
    have win207 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g207,of_decide_eq_true rfl,(mask hu g207 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩)⟩
    have win208 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g208,of_decide_eq_true rfl,(mask hu g208 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩)⟩
    have win209 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g209,of_decide_eq_true rfl,(mask hu g209 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩)⟩
    have win210 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g210,of_decide_eq_true rfl,(mask hu g210 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩)⟩
    have win211 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g211,of_decide_eq_true rfl,(mask hu g211 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩)⟩
    have win212 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g212,of_decide_eq_true rfl,(mask hu g212 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩)⟩
    have win213 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g213,of_decide_eq_true rfl,(mask hu g213 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩)⟩
    have win214 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g214,of_decide_eq_true rfl,(mask hu g214 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩)⟩
    have win215 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g215,of_decide_eq_true rfl,(mask hu g215 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩)⟩
    have win216 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g216,of_decide_eq_true rfl,(mask hu g216 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩)⟩
    have win217 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g217,of_decide_eq_true rfl,(mask hu g217 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩)⟩
    have win218 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g218,of_decide_eq_true rfl,(mask hu g218 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩)⟩
    have win219 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g219,of_decide_eq_true rfl,(mask hu g219 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩)⟩
    have win220 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g220,of_decide_eq_true rfl,(mask hu g220 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩)⟩
    have win221 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g221,of_decide_eq_true rfl,(mask hu g221 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩)⟩
    have win222 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g222,of_decide_eq_true rfl,(mask hu g222 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩)⟩
    have win223 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g223,of_decide_eq_true rfl,(mask hu g223 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩)⟩
    have win224 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g224,of_decide_eq_true rfl,(mask hu g224 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩)⟩
    have win225 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g225,of_decide_eq_true rfl,(mask hu g225 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩)⟩
    have win226 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g226,of_decide_eq_true rfl,(mask hu g226 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩)⟩
    have win227 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g227,of_decide_eq_true rfl,(mask hu g227 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩)⟩
    have win228 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g228,of_decide_eq_true rfl,(mask hu g228 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩)⟩
    have win229 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g229,of_decide_eq_true rfl,(mask hu g229 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩)⟩
    have win230 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g230,of_decide_eq_true rfl,(mask hu g230 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩)⟩
    have win252 (m7 : ¬G.Adj 3 4) : R :=
      ⟨g252,of_decide_eq_true rfl,(mask hu g252 [(3,4)] rfl ⟨m7,trivial⟩)⟩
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
    exact split5
  )
theorem cell12221_4 : Cell l12221 4 800 26 1 cats12221_4 win_12221_4 :=
  finish quality12221_4 tops12221_4 upper_12221_4 values_12221_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok12221_5_g255 : Sound l12221 5 full12221 (g255,[]) :=
  check (fun i j => (([[0,1,2,0,0,0,0,0],[0,0,1,2,3,0,0,0],[0,0,0,0,1,2,3,0],[0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats12221_5 : List (Entry 7) := [
  (g255,[])]
theorem quality12221_5 : Quality l12221 5 full12221 cats12221_5 :=
  mkQuality (C := cats12221_5) (cons (p := Sound l12221 5 full12221) ok12221_5_g255 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops12221_5 (r : ℕ) : Tops l12221 r (cats12221_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats12221_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_12221 G h
    have win255 : R :=
      ⟨g255,of_decide_eq_true rfl,(mask hu g255 [] rfl trivial)⟩
    exact win255
  )
theorem cell12221_5 {r : ℕ} (hr : 5 ≤ r) : Cell l12221 r 1200 1 1 cats12221_5 win_12221_5 :=
  finish (relax hr quality12221_5) (tops12221_5 r) (fun G h _ => upper_12221_5 G h) values_12221_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl


end Bridge.Freq
