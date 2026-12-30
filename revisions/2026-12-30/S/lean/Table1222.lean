import Cells
namespace Bridge.Freq
open Count25 Count25.TreeDP Count25.Local Count25.Classify Count25.Cover SimpleGraph
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
theorem ok1222_4_g152 : Sound l1222 4 full1222 (g152,[(3,4)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,2,0,0,0,0],[0,0,0,0,0,1,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g120 : Sound l1222 4 full1222 (g120,[(1,2),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g119 : Sound l1222 4 full1222 (g119,[(1,2),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g118 : Sound l1222 4 full1222 (g118,[(1,2),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g117 : Sound l1222 4 full1222 (g117,[(1,2),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g116 : Sound l1222 4 full1222 (g116,[(1,2),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,0,1,2,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g115 : Sound l1222 4 full1222 (g115,[(1,3),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g114 : Sound l1222 4 full1222 (g114,[(1,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g113 : Sound l1222 4 full1222 (g113,[(1,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g112 : Sound l1222 4 full1222 (g112,[(1,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g111 : Sound l1222 4 full1222 (g111,[(1,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,0,2,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g110 : Sound l1222 4 full1222 (g110,[(1,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g109 : Sound l1222 4 full1222 (g109,[(1,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g108 : Sound l1222 4 full1222 (g108,[(1,4),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g107 : Sound l1222 4 full1222 (g107,[(1,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g106 : Sound l1222 4 full1222 (g106,[(1,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,0,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g105 : Sound l1222 4 full1222 (g105,[(2,3),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g104 : Sound l1222 4 full1222 (g104,[(2,3),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g103 : Sound l1222 4 full1222 (g103,[(2,3),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g102 : Sound l1222 4 full1222 (g102,[(2,3),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g101 : Sound l1222 4 full1222 (g101,[(2,3),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,0,2,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g100 : Sound l1222 4 full1222 (g100,[(2,4),(3,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,0,1,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g099 : Sound l1222 4 full1222 (g099,[(2,4),(3,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,0,1,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g098 : Sound l1222 4 full1222 (g098,[(2,4),(4,5)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g097 : Sound l1222 4 full1222 (g097,[(2,4),(4,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,1,0,2,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

theorem ok1222_4_g096 : Sound l1222 4 full1222 (g096,[(2,4),(5,6)]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,0,1,2,0,0],[0,0,0,0,0,0,1]] : List (List (Fin 3)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1222_4 : List (Entry 6) := [
  (g152,[(3,4)]),
  (g120,[(1,2),(3,5)]),
  (g119,[(1,2),(3,6)]),
  (g118,[(1,2),(4,5)]),
  (g117,[(1,2),(4,6)]),
  (g116,[(1,2),(5,6)]),
  (g115,[(1,3),(3,5)]),
  (g114,[(1,3),(3,6)]),
  (g113,[(1,3),(4,5)]),
  (g112,[(1,3),(4,6)]),
  (g111,[(1,3),(5,6)]),
  (g110,[(1,4),(3,5)]),
  (g109,[(1,4),(3,6)]),
  (g108,[(1,4),(4,5)]),
  (g107,[(1,4),(4,6)]),
  (g106,[(1,4),(5,6)]),
  (g105,[(2,3),(3,5)]),
  (g104,[(2,3),(3,6)]),
  (g103,[(2,3),(4,5)]),
  (g102,[(2,3),(4,6)]),
  (g101,[(2,3),(5,6)]),
  (g100,[(2,4),(3,5)]),
  (g099,[(2,4),(3,6)]),
  (g098,[(2,4),(4,5)]),
  (g097,[(2,4),(4,6)]),
  (g096,[(2,4),(5,6)])]
theorem quality1222_4 : Quality l1222 4 full1222 cats1222_4 :=
  mkQuality (C := cats1222_4) (cons (p := Sound l1222 4 full1222) ok1222_4_g152 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g120 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g119 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g118 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g117 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g116 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g115 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g114 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g113 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g112 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g111 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g110 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g109 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g108 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g107 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g106 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g105 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g104 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g103 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g102 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g101 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g100 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g099 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g098 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g097 (
    cons (p := Sound l1222 4 full1222) ok1222_4_g096 (
    nil)))))))))))))))))))))))))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1222_4 : Tops l1222 4 (cats1222_4.map Prod.fst) := by
  intro G h hf
  let R := ∃ E ∈ cats1222_4.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1222 G h
    have win96 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g096,of_decide_eq_true rfl,(mask hu g096 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩)⟩
    have win97 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g097,of_decide_eq_true rfl,(mask hu g097 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩)⟩
    have win98 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g098,of_decide_eq_true rfl,(mask hu g098 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩)⟩
    have win99 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g099,of_decide_eq_true rfl,(mask hu g099 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩)⟩
    have win100 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g100,of_decide_eq_true rfl,(mask hu g100 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩)⟩
    have win101 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g101,of_decide_eq_true rfl,(mask hu g101 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩)⟩
    have win102 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g102,of_decide_eq_true rfl,(mask hu g102 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩)⟩
    have win103 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g103,of_decide_eq_true rfl,(mask hu g103 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩)⟩
    have win104 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g104,of_decide_eq_true rfl,(mask hu g104 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩)⟩
    have win105 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g105,of_decide_eq_true rfl,(mask hu g105 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩)⟩
    have win106 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g106,of_decide_eq_true rfl,(mask hu g106 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩)⟩
    have win107 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g107,of_decide_eq_true rfl,(mask hu g107 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩)⟩
    have win108 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g108,of_decide_eq_true rfl,(mask hu g108 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩)⟩
    have win109 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g109,of_decide_eq_true rfl,(mask hu g109 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩)⟩
    have win110 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g110,of_decide_eq_true rfl,(mask hu g110 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩)⟩
    have win111 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g111,of_decide_eq_true rfl,(mask hu g111 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩)⟩
    have win112 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g112,of_decide_eq_true rfl,(mask hu g112 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩)⟩
    have win113 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g113,of_decide_eq_true rfl,(mask hu g113 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩)⟩
    have win114 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g114,of_decide_eq_true rfl,(mask hu g114 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩)⟩
    have win115 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g115,of_decide_eq_true rfl,(mask hu g115 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩)⟩
    have win116 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
      ⟨g116,of_decide_eq_true rfl,(mask hu g116 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩)⟩
    have win117 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
      ⟨g117,of_decide_eq_true rfl,(mask hu g117 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩)⟩
    have win118 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
      ⟨g118,of_decide_eq_true rfl,(mask hu g118 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩)⟩
    have win119 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
      ⟨g119,of_decide_eq_true rfl,(mask hu g119 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩)⟩
    have win120 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
      ⟨g120,of_decide_eq_true rfl,(mask hu g120 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩)⟩
    have win152 (m7 : ¬G.Adj 3 4) : R :=
      ⟨g152,of_decide_eq_true rfl,(mask hu g152 [(3,4)] rfl ⟨m7,trivial⟩)⟩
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
    exact split5
  )
theorem cell1222_4 : Cell l1222 4 320 26 1 cats1222_4 win_1222_4 :=
  finish quality1222_4 tops1222_4 upper_1222_4 values_1222_4
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl

theorem ok1222_5_g200 : Sound l1222 5 full1222 (g200,[]) :=
  check (fun i j => (([[0,1,2,0,0,0,0],[0,0,1,2,3,0,0],[0,0,0,0,1,2,3],[0,0,0,0,0,0,1]] : List (List (Fin 4)))[i]?.getD [])[j.val]?.getD 0) (by decide) (of_decide_eq_true rfl)

def cats1222_5 : List (Entry 6) := [
  (g200,[])]
theorem quality1222_5 : Quality l1222 5 full1222 cats1222_5 :=
  mkQuality (C := cats1222_5) (cons (p := Sound l1222 5 full1222) ok1222_5_g200 (
    nil))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
theorem tops1222_5 (r : ℕ) : Tops l1222 r (cats1222_5.map Prod.fst) := by
  intro G h _
  let R := ∃ E ∈ cats1222_5.map Prod.fst, G ≤ graph E
  exact (by
    have hu := band_1222 G h
    have win200 : R :=
      ⟨g200,of_decide_eq_true rfl,(mask hu g200 [] rfl trivial)⟩
    exact win200
  )
theorem cell1222_5 {r : ℕ} (hr : 5 ≤ r) : Cell l1222 r 480 1 1 cats1222_5 win_1222_5 :=
  finish (relax hr quality1222_5) (tops1222_5 r) (fun G h _ => upper_1222_5 G h) values_1222_5
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl


end Bridge.Freq
