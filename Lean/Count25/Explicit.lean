import Count25.Rule

/-! # The equality lists written as complete bands minus specified internal edges -/

open SimpleGraph
namespace Count25
namespace Explicit

open Classify Local

/-- The vertices have the displayed levels. All pairs in equal or consecutive levels
are included, except the specific omitted pairs. Every list is in lexicographic order. -/
def band {n : ℕ} (l : Fin (n+1) → ℕ) (deleted : EdgeList n) : EdgeList n :=
  (List.finRange (n+1)).flatMap fun u ↦
    ((List.finRange (n+1)).filter fun v ↦
      decide (u < v ∧ l u ≤ l v + 1 ∧ l v ≤ l u + 1 ∧ (u,v) ∉ deleted)).map (u,·)

def choices {n : ℕ} (l : Fin (n+1) → ℕ) (deletions : GraphList n) : GraphList n :=
  deletions.map (band l)

theorem one_list : win_121_4 = choices l121 [[]] := of_decide_eq_true rfl

theorem two4_list : win_1221_4 = choices l1221 [[(3,4)],[(1,2)]] := of_decide_eq_true rfl

theorem two5_list : win_1221_5 = choices l1221 [[]] := of_decide_eq_true rfl

theorem d3r4_left : win_1231_4 = choices l1231
    [[(1,2),(4,5)],[(1,2),(3,5)],[(1,2),(3,4)]] := of_decide_eq_true rfl

theorem d3r4_right : win_1321_4 = choices l1321
    [[(2,3),(4,5)],[(1,3),(4,5)],[(1,2),(4,5)]] := of_decide_eq_true rfl

theorem long4_list : win_12221_4 = choices l12221 [[(3,4)]] := of_decide_eq_true rfl

theorem d3r5_left : win_1231_5 = choices l1231
    [[(4,5)],[(3,5)],[(3,4)],[(1,2)]] := of_decide_eq_true rfl

theorem d3r5_right : win_1321_5 = choices l1321
    [[(4,5)],[(2,3)],[(1,3)],[(1,2)]] := of_decide_eq_true rfl

theorem long5_list : win_12221_5 = choices l12221 [[]] := of_decide_eq_true rfl

theorem full_left : win_1231_6 = choices l1231 [[]] := of_decide_eq_true rfl

theorem full_right : win_1321_6 = choices l1321 [[]] := of_decide_eq_true rfl

/-- Symmetric pairs of descriptions deliberately allow repetitions up to isomorphism. -/
def small4 (A : Net) :=
  Hit (choices l1231 [[(1,2),(4,5)],[(1,2),(3,5)],[(1,2),(3,4)]]) A ∨
  Hit (choices l1321 [[(2,3),(4,5)],[(1,3),(4,5)],[(1,2),(4,5)]]) A
def large4 := Hit (choices l12221 [[(3,4)]])
def small5 (A : Net) :=
  Hit (choices l1231 [[(4,5)],[(3,5)],[(3,4)],[(1,2)]]) A ∨
  Hit (choices l1321 [[(4,5)],[(2,3)],[(1,3)],[(1,2)]]) A
def large5 := Hit (choices l12221 [[]])
def free (A : Net) := Hit (choices l1231 [[]]) A ∨ Hit (choices l1321 [[]]) A

theorem s4 : shortK4 = small4 :=
  funext fun A ↦ congrArg₂ Or (congrArg (fun L ↦ Hit L A) d3r4_left)
    (congrArg (fun L ↦ Hit L A) d3r4_right)

theorem l4 : longK4 = large4 := congrArg Hit long4_list

theorem s5 : shortK5 = small5 :=
  funext fun A ↦ congrArg₂ Or (congrArg (fun L ↦ Hit L A) d3r5_left)
    (congrArg (fun L ↦ Hit L A) d3r5_right)

theorem l5 : longK5 = large5 := congrArg Hit long5_list

theorem f6 : threeFull = free :=
  funext fun A ↦ congrArg₂ Or (congrArg (fun L ↦ Hit L A) full_left)
    (congrArg (fun L ↦ Hit L A) full_right)


structure Row where
  height : ℕ
  value : ℕ
  wins : Net → Prop

def row (d : ℕ) : ℕ → Row
  | 4 => match d with
    | 3 => ⟨3,576,small4⟩
    | _ => ⟨4,800,large4⟩
  | 5 => match d with
    | 3 => ⟨3,864,small5⟩
    | _ => ⟨4,1200,large5⟩
  | _ => ⟨3,1296,free⟩

def Claim (d r : ℕ) :=
  Solution 3 d r (row d r).height (row d r).value (Solo (row d r).wins)

theorem change {d r h t : ℕ} {A B : Net → Prop} (e : A = B)
    (s : Solution 3 d r h t (Solo A)) : Solution 3 d r h t (Solo B) :=
  (congrArg (fun W ↦ Solution 3 d r h t (Solo W)) e).mp s

theorem rows (j k : ℕ) : Claim (j+3) (k+4) :=
  match k with
  | 0 => match j with
    | 0 => change s4 third_4_3
    | i+1 => change l4 (third_4_long (Nat.le_add_left 4 i))
  | 1 => match j with
    | 0 => change s5 third_5_3
    | i+1 => change l5 (third_5_long (Nat.le_add_left 4 i))
  | m+2 => change f6 (third_free (Nat.le_add_left 3 j) (Nat.le_add_left 6 m))

theorem all_three {d r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r) : Claim d r :=
  (congrArg₂ Claim (Nat.sub_add_cancel hd) (Nat.sub_add_cancel hr)).mp (rows _ _)

theorem value {d r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Rule.best 3 d r = (row d r).value :=
  (Rule.best_eq 3 d r).trans (all_three hd hr).value

theorem equality {d r : ℕ} (hd : 3 ≤ d) (hr : 4 ≤ r) {V : Type} [Finite V]
    (G : SimpleGraph V) :
    (Admissible 3 d r G ∧ tau G = (row d r).value) ↔
    ∃ (P : Net) (x : Layout.Vec), (row d r).wins P ∧
      (row d r).height + (x 0 + x 1) = d ∧ Nonempty ((Layout.build [P] x).G ≃g G) :=
  have amount : ∀ P (x : Layout.Vec),
      Budget [P] (row d r).height d x ↔ (row d r).height + (x 0 + x 1) = d :=
    fun _ x ↦
      have sum : ∑ i ∈ Finset.range 2, x i = x 0 + x 1 :=
        (Finset.sum_range_succ x 1).trans (congrArg (· + x 1) (Finset.sum_range_one x))
      iff_of_eq (congrArg (fun z ↦ (row d r).height + z = d) sum)
  ((all_three hd hr).exact G).trans
    ⟨fun ⟨_,x,⟨P,e,h⟩,a,b⟩ ↦
       ⟨P,x,h,(amount P x).mp ((congrArg (fun L ↦ Budget L (row d r).height d x) e).mp a),
        (congrArg (fun L ↦ Nonempty ((Layout.build L x).G ≃g G)) e).mp b⟩,
      fun ⟨P,x,h,a,b⟩ ↦ ⟨[P],x,⟨P,rfl,h⟩,(amount P x).mpr a,b⟩⟩

end Explicit
end Count25
