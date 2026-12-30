import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok1231_4_g203 : Sound l1231 4 full1231 (g203,[(1,2),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,2,1,1,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g204 : Sound l1231 4 full1231 (g204,[(1,2),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,1,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g205 : Sound l1231 4 full1231 (g205,[(1,2),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,1,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g179 : Sound l1231 4 full1231 (g179,[(1,3),(1,4),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g178 : Sound l1231 4 full1231 (g178,[(1,3),(1,5),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g177 : Sound l1231 4 full1231 (g177,[(1,3),(2,4),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,1,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g176 : Sound l1231 4 full1231 (g176,[(1,3),(2,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,1,2,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g175 : Sound l1231 4 full1231 (g175,[(1,3),(2,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,1,2,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g174 : Sound l1231 4 full1231 (g174,[(1,3),(2,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,1,2,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g173 : Sound l1231 4 full1231 (g173,[(1,3),(2,5),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,1,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g172 : Sound l1231 4 full1231 (g172,[(1,3),(2,5),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,1,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g171 : Sound l1231 4 full1231 (g171,[(1,3),(2,5),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,1,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g170 : Sound l1231 4 full1231 (g170,[(1,3),(2,5),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,1,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g202 : Sound l1231 4 full1231 (g202,[(1,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,2,0,1,1,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g169 : Sound l1231 4 full1231 (g169,[(1,4),(1,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g168 : Sound l1231 4 full1231 (g168,[(1,4),(2,3),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g167 : Sound l1231 4 full1231 (g167,[(1,4),(2,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,0,2,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g166 : Sound l1231 4 full1231 (g166,[(1,4),(2,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,0,2,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g165 : Sound l1231 4 full1231 (g165,[(1,4),(2,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,0,2,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g164 : Sound l1231 4 full1231 (g164,[(1,4),(2,5),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,1,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g163 : Sound l1231 4 full1231 (g163,[(1,4),(2,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,1,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g162 : Sound l1231 4 full1231 (g162,[(1,4),(2,5),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,1,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g161 : Sound l1231 4 full1231 (g161,[(1,4),(2,5),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,1,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g201 : Sound l1231 4 full1231 (g201,[(1,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,2,1,0,1,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g160 : Sound l1231 4 full1231 (g160,[(1,5),(2,3),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g159 : Sound l1231 4 full1231 (g159,[(1,5),(2,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,2,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g158 : Sound l1231 4 full1231 (g158,[(1,5),(2,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,2,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g157 : Sound l1231 4 full1231 (g157,[(1,5),(2,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,1,2,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g156 : Sound l1231 4 full1231 (g156,[(1,5),(2,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,1,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g155 : Sound l1231 4 full1231 (g155,[(1,5),(2,4),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,1,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g154 : Sound l1231 4 full1231 (g154,[(1,5),(2,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,1,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g153 : Sound l1231 4 full1231 (g153,[(1,5),(2,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,1,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g199 : Sound l1231 4 full1231 (g199,[(1,5),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,2,1,1,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g151 : Sound l1231 4 full1231 (g151,[(2,3),(2,4),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,0,2,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g150 : Sound l1231 4 full1231 (g150,[(2,3),(2,5),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g198 : Sound l1231 4 full1231 (g198,[(2,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,2,0,0,1,1,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g149 : Sound l1231 4 full1231 (g149,[(2,4),(2,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g197 : Sound l1231 4 full1231 (g197,[(2,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,2,0,1,0,1,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g196 : Sound l1231 4 full1231 (g196,[(2,5),(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,2,0,1,1,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_4_g148 : Sound l1231 4 full1231 (g148,[(3,4),(3,5),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,2,0,0,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,0]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1231_4 : List (Entry 6) := [
  (g203,[(1,2),(4,5)]),
  (g204,[(1,2),(3,5)]),
  (g205,[(1,2),(3,4)]),
  (g179,[(1,3),(1,4),(3,4)]),
  (g178,[(1,3),(1,5),(3,5)]),
  (g177,[(1,3),(2,4),(3,4)]),
  (g176,[(1,3),(2,4),(3,6)]),
  (g175,[(1,3),(2,4),(4,6)]),
  (g174,[(1,3),(2,4),(5,6)]),
  (g173,[(1,3),(2,5),(3,5)]),
  (g172,[(1,3),(2,5),(3,6)]),
  (g171,[(1,3),(2,5),(4,6)]),
  (g170,[(1,3),(2,5),(5,6)]),
  (g202,[(1,3),(4,5)]),
  (g169,[(1,4),(1,5),(4,5)]),
  (g168,[(1,4),(2,3),(3,4)]),
  (g167,[(1,4),(2,3),(3,6)]),
  (g166,[(1,4),(2,3),(4,6)]),
  (g165,[(1,4),(2,3),(5,6)]),
  (g164,[(1,4),(2,5),(3,6)]),
  (g163,[(1,4),(2,5),(4,5)]),
  (g162,[(1,4),(2,5),(4,6)]),
  (g161,[(1,4),(2,5),(5,6)]),
  (g201,[(1,4),(3,5)]),
  (g160,[(1,5),(2,3),(3,5)]),
  (g159,[(1,5),(2,3),(3,6)]),
  (g158,[(1,5),(2,3),(4,6)]),
  (g157,[(1,5),(2,3),(5,6)]),
  (g156,[(1,5),(2,4),(3,6)]),
  (g155,[(1,5),(2,4),(4,5)]),
  (g154,[(1,5),(2,4),(4,6)]),
  (g153,[(1,5),(2,4),(5,6)]),
  (g199,[(1,5),(3,4)]),
  (g151,[(2,3),(2,4),(3,4)]),
  (g150,[(2,3),(2,5),(3,5)]),
  (g198,[(2,3),(4,5)]),
  (g149,[(2,4),(2,5),(4,5)]),
  (g197,[(2,4),(3,5)]),
  (g196,[(2,5),(3,4)]),
  (g148,[(3,4),(3,5),(4,5)])]
theorem quality1231_4 : Quality l1231 4 full1231 cats1231_4 :=
  mkQuality (C := cats1231_4) (cons (p := Sound l1231 4 full1231) ok1231_4_g203 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g204 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g205 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g179 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g178 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g177 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g176 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g175 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g174 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g173 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g172 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g171 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g170 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g202 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g169 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g168 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g167 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g166 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g165 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g164 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g163 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g162 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g161 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g201 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g160 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g159 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g158 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g157 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g156 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g155 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g154 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g153 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g199 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g151 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g150 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g198 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g149 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g197 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g196 (
    cons (p := Sound l1231 4 full1231) ok1231_4_g148 (
    nil)))))))))))))))))))))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1231_4 : Tops l1231 4 (cats1231_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1231_4.map Prod.fst, G ≤ graph E
  exact (by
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
      ⟨g148,of_decide_eq_true rfl,(mask hu g148 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m12,trivial⟩)⟩
    have win149 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g149,of_decide_eq_true rfl,(mask hu g149 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m12,trivial⟩)⟩
    have win150 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g150,of_decide_eq_true rfl,(mask hu g150 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩)⟩
    have win151 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g151,of_decide_eq_true rfl,(mask hu g151 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩)⟩
    have win153 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g153,of_decide_eq_true rfl,(mask hu g153 [(1,5),(2,4),(5,6)] rfl ⟨m5,m7,m14,trivial⟩)⟩
    have win154 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g154,of_decide_eq_true rfl,(mask hu g154 [(1,5),(2,4),(4,6)] rfl ⟨m5,m7,m13,trivial⟩)⟩
    have win155 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g155,of_decide_eq_true rfl,(mask hu g155 [(1,5),(2,4),(4,5)] rfl ⟨m5,m7,m12,trivial⟩)⟩
    have win156 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g156,of_decide_eq_true rfl,(mask hu g156 [(1,5),(2,4),(3,6)] rfl ⟨m5,m7,m11,trivial⟩)⟩
    have win157 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g157,of_decide_eq_true rfl,(mask hu g157 [(1,5),(2,3),(5,6)] rfl ⟨m5,m6,m14,trivial⟩)⟩
    have win158 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g158,of_decide_eq_true rfl,(mask hu g158 [(1,5),(2,3),(4,6)] rfl ⟨m5,m6,m13,trivial⟩)⟩
    have win159 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g159,of_decide_eq_true rfl,(mask hu g159 [(1,5),(2,3),(3,6)] rfl ⟨m5,m6,m11,trivial⟩)⟩
    have win160 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g160,of_decide_eq_true rfl,(mask hu g160 [(1,5),(2,3),(3,5)] rfl ⟨m5,m6,m10,trivial⟩)⟩
    have win161 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g161,of_decide_eq_true rfl,(mask hu g161 [(1,4),(2,5),(5,6)] rfl ⟨m4,m8,m14,trivial⟩)⟩
    have win162 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g162,of_decide_eq_true rfl,(mask hu g162 [(1,4),(2,5),(4,6)] rfl ⟨m4,m8,m13,trivial⟩)⟩
    have win163 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g163,of_decide_eq_true rfl,(mask hu g163 [(1,4),(2,5),(4,5)] rfl ⟨m4,m8,m12,trivial⟩)⟩
    have win164 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g164,of_decide_eq_true rfl,(mask hu g164 [(1,4),(2,5),(3,6)] rfl ⟨m4,m8,m11,trivial⟩)⟩
    have win165 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g165,of_decide_eq_true rfl,(mask hu g165 [(1,4),(2,3),(5,6)] rfl ⟨m4,m6,m14,trivial⟩)⟩
    have win166 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g166,of_decide_eq_true rfl,(mask hu g166 [(1,4),(2,3),(4,6)] rfl ⟨m4,m6,m13,trivial⟩)⟩
    have win167 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g167,of_decide_eq_true rfl,(mask hu g167 [(1,4),(2,3),(3,6)] rfl ⟨m4,m6,m11,trivial⟩)⟩
    have win168 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g168,of_decide_eq_true rfl,(mask hu g168 [(1,4),(2,3),(3,4)] rfl ⟨m4,m6,m9,trivial⟩)⟩
    have win169 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g169,of_decide_eq_true rfl,(mask hu g169 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m12,trivial⟩)⟩
    have win170 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g170,of_decide_eq_true rfl,(mask hu g170 [(1,3),(2,5),(5,6)] rfl ⟨m3,m8,m14,trivial⟩)⟩
    have win171 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g171,of_decide_eq_true rfl,(mask hu g171 [(1,3),(2,5),(4,6)] rfl ⟨m3,m8,m13,trivial⟩)⟩
    have win172 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g172,of_decide_eq_true rfl,(mask hu g172 [(1,3),(2,5),(3,6)] rfl ⟨m3,m8,m11,trivial⟩)⟩
    have win173 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g173,of_decide_eq_true rfl,(mask hu g173 [(1,3),(2,5),(3,5)] rfl ⟨m3,m8,m10,trivial⟩)⟩
    have win174 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
      ⟨g174,of_decide_eq_true rfl,(mask hu g174 [(1,3),(2,4),(5,6)] rfl ⟨m3,m7,m14,trivial⟩)⟩
    have win175 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
      ⟨g175,of_decide_eq_true rfl,(mask hu g175 [(1,3),(2,4),(4,6)] rfl ⟨m3,m7,m13,trivial⟩)⟩
    have win176 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
      ⟨g176,of_decide_eq_true rfl,(mask hu g176 [(1,3),(2,4),(3,6)] rfl ⟨m3,m7,m11,trivial⟩)⟩
    have win177 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g177,of_decide_eq_true rfl,(mask hu g177 [(1,3),(2,4),(3,4)] rfl ⟨m3,m7,m9,trivial⟩)⟩
    have win178 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g178,of_decide_eq_true rfl,(mask hu g178 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩)⟩
    have win179 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g179,of_decide_eq_true rfl,(mask hu g179 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩)⟩
    have win196 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g196,of_decide_eq_true rfl,(mask hu g196 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩)⟩
    have win197 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g197,of_decide_eq_true rfl,(mask hu g197 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩)⟩
    have win198 (m6 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g198,of_decide_eq_true rfl,(mask hu g198 [(2,3),(4,5)] rfl ⟨m6,m12,trivial⟩)⟩
    have win199 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g199,of_decide_eq_true rfl,(mask hu g199 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩)⟩
    have win201 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g201,of_decide_eq_true rfl,(mask hu g201 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩)⟩
    have win202 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g202,of_decide_eq_true rfl,(mask hu g202 [(1,3),(4,5)] rfl ⟨m3,m12,trivial⟩)⟩
    have win203 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
      ⟨g203,of_decide_eq_true rfl,(mask hu g203 [(1,2),(4,5)] rfl ⟨m2,m12,trivial⟩)⟩
    have win204 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
      ⟨g204,of_decide_eq_true rfl,(mask hu g204 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩)⟩
    have win205 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
      ⟨g205,of_decide_eq_true rfl,(mask hu g205 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩)⟩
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
    exact split32
  )
theorem cell1231_4 : Cell l1231 4 576 40 3 cats1231_4 win_1231_4 :=
  finish quality1231_4 tops1231_4 upper_1231_4 values_1231_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1231_5_g242 : Sound l1231 5 full1231 (g242,[(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,2,3,0,0,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g243 : Sound l1231 5 full1231 (g243,[(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,2,0,3,0,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g244 : Sound l1231 5 full1231 (g244,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,2,0,0,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g251 : Sound l1231 5 full1231 (g251,[(1,2)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g250 : Sound l1231 5 full1231 (g250,[(1,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g249 : Sound l1231 5 full1231 (g249,[(1,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g248 : Sound l1231 5 full1231 (g248,[(1,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,3,0,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g247 : Sound l1231 5 full1231 (g247,[(2,3)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g246 : Sound l1231 5 full1231 (g246,[(2,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,3,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1231_5_g245 : Sound l1231 5 full1231 (g245,[(2,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,3,0,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1231_5 : List (Entry 6) := [
  (g242,[(4,5)]),
  (g243,[(3,5)]),
  (g244,[(3,4)]),
  (g251,[(1,2)]),
  (g250,[(1,3)]),
  (g249,[(1,4)]),
  (g248,[(1,5)]),
  (g247,[(2,3)]),
  (g246,[(2,4)]),
  (g245,[(2,5)])]
theorem quality1231_5 : Quality l1231 5 full1231 cats1231_5 :=
  mkQuality (C := cats1231_5) (cons (p := Sound l1231 5 full1231) ok1231_5_g242 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g243 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g244 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g251 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g250 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g249 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g248 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g247 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g246 (
    cons (p := Sound l1231 5 full1231) ok1231_5_g245 (
    nil)))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1231_5 : Tops l1231 5 (cats1231_5.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1231_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1231 G h
    have win242 (m12 : ¬G.Adj 4 5) : R :=
      ⟨g242,of_decide_eq_true rfl,(mask hu g242 [(4,5)] rfl ⟨m12,trivial⟩)⟩
    have win243 (m10 : ¬G.Adj 3 5) : R :=
      ⟨g243,of_decide_eq_true rfl,(mask hu g243 [(3,5)] rfl ⟨m10,trivial⟩)⟩
    have win244 (m9 : ¬G.Adj 3 4) : R :=
      ⟨g244,of_decide_eq_true rfl,(mask hu g244 [(3,4)] rfl ⟨m9,trivial⟩)⟩
    have win245 (m8 : ¬G.Adj 2 5) : R :=
      ⟨g245,of_decide_eq_true rfl,(mask hu g245 [(2,5)] rfl ⟨m8,trivial⟩)⟩
    have win246 (m7 : ¬G.Adj 2 4) : R :=
      ⟨g246,of_decide_eq_true rfl,(mask hu g246 [(2,4)] rfl ⟨m7,trivial⟩)⟩
    have win247 (m6 : ¬G.Adj 2 3) : R :=
      ⟨g247,of_decide_eq_true rfl,(mask hu g247 [(2,3)] rfl ⟨m6,trivial⟩)⟩
    have win248 (m5 : ¬G.Adj 1 5) : R :=
      ⟨g248,of_decide_eq_true rfl,(mask hu g248 [(1,5)] rfl ⟨m5,trivial⟩)⟩
    have win249 (m4 : ¬G.Adj 1 4) : R :=
      ⟨g249,of_decide_eq_true rfl,(mask hu g249 [(1,4)] rfl ⟨m4,trivial⟩)⟩
    have win250 (m3 : ¬G.Adj 1 3) : R :=
      ⟨g250,of_decide_eq_true rfl,(mask hu g250 [(1,3)] rfl ⟨m3,trivial⟩)⟩
    have win251 (m2 : ¬G.Adj 1 2) : R :=
      ⟨g251,of_decide_eq_true rfl,(mask hu g251 [(1,2)] rfl ⟨m2,trivial⟩)⟩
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
    exact split0
  )
theorem cell1231_5 : Cell l1231 5 864 10 4 cats1231_5 win_1231_5 :=
  finish quality1231_5 tops1231_5 upper_1231_5 values_1231_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1231_6_g254 : Sound l1231 6 full1231 (g254,[]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,3,4,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,0]] : List (List (Fin 5)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1231_6 : List (Entry 6) := [
  (g254,[])]
theorem quality1231_6 : Quality l1231 6 full1231 cats1231_6 :=
  mkQuality (C := cats1231_6) (cons (p := Sound l1231 6 full1231) ok1231_6_g254 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1231_6 (r : ℕ) : Tops l1231 r (cats1231_6.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats1231_6.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1231 G h
    have win254 : R :=
      ⟨g254,of_decide_eq_true rfl,(mask hu g254 [] rfl trivial)⟩
    exact win254
  )
theorem cell1231_6 {r : ℕ} (hr : 6 ≤ r) : Cell l1231 r 1296 1 1 cats1231_6 win_1231_6 :=
  finish (relax hr quality1231_6) (tops1231_6 r) (fun G h _ => upper_1231_6 G h) values_1231_6
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

end Bridge.Freq
