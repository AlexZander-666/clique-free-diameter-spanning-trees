import Count25.Optimum
import Mathlib.Combinatorics.SimpleGraph.Star

/-! # The parameter set is never empty -/

open SimpleGraph
namespace Count25
namespace Layout
open Net
variable (w : ℕ) {r d : ℕ}

def broomHead (w : ℕ) : Net where
  V := Fin (w+2)
  G := starGraph 0
  o := 0
  z := 1
  conn := connected_starGraph _

theorem head_ht : (broomHead w).ht = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj Fin.zero_ne_one)

theorem head_cost : (broomHead w).cost = w :=
  (congrArg₂ Nat.sub (Nat.card_fin (w+2)) (congrArg Nat.succ (head_ht w))).trans
    (Nat.add_sub_cancel w 2)

theorem head_root : (broomHead w).Rooted :=
  fun x ↦ (Classical.em ((broomHead w).o = x)).elim
    (fun e ↦ ((congrArg ((broomHead w).G.dist (broomHead w).o) e.symm).trans
       dist_self).trans_le (Nat.zero_le _))
    (fun e ↦ (dist_eq_one_iff_adj.mpr
      (starGraph_center_adj (r := (0 : Fin (w+2))) e)).trans_le (head_ht w).symm.le)

theorem head_small (hd : 3 ≤ d) : (broomHead w).Small d :=
  let P := broomHead w
  fun x y ↦ (P.conn.dist_triangle (v := P.o)).trans
    ((Nat.add_le_add (dist_comm.trans_le ((head_root w x).trans_eq (head_ht w)))
      ((head_root w y).trans_eq (head_ht w))).trans ((Nat.le_succ 2).trans hd))

theorem broom (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Admissible w d r ((broomHead w).extend (d-1)).G :=
  let A := broomHead w
  let P := A.extend (d-1)
  have d1 : 1 ≤ d := (Nat.le_succ 1).trans ((Nat.le_succ 2).trans hd)
  have e : P.ht = d := (A.ext_ht _).trans
    ((congrArg (d-1 + ·) (head_ht w)).trans (Nat.sub_add_cancel d1))
  have ok : A.Good (0 + (d-1)) d :=
    ⟨head_small w hd,fun x ↦ (head_small w hd x _).trans_eq
      ((Nat.sub_add_cancel d1).symm.trans
        (congrArg₂ Nat.add (Nat.zero_add _).symm (head_ht w).symm))⟩
  have exact := (A.ext_good (head_root w) (d-1) 0 d ((Nat.zero_add _).trans e).le).mpr ok
  have free : A.G.CliqueFree r := (isTree_starGraph (0 : Fin (w+2))).isAcyclic.cliqueFree
    ((Nat.le_succ 3).trans hr)
  have big : 2 < r := (Nat.le_succ 3).trans hr
  ⟨hd,hr,P.size_eq.trans (congrArg₂ Nat.add (congrArg Nat.succ e)
    ((A.ext_cost _).trans (head_cost w))),P.conn,
    (P.whole.mpr ((congrArg (P.Good 0) e).mpr exact)).trans e,(A.ext_free big _).mpr free⟩

theorem nonempty (hd : 3 ≤ d) (hr : 4 ≤ r) : (feasible w d r).Nonempty :=
  let ⟨L,_,c,h,_,_⟩ := complete (broom w hd hr)
  ⟨L,in_feasible c h⟩

theorem attained (hd : 3 ≤ d) (hr : 4 ≤ r) :
    ∃ P : Net, Admissible w d r P.G ∧ tau P.G = optimum w d r :=
  attained_of_nonempty hd hr (nonempty w hd hr)

end Layout
end Count25
