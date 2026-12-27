import Count25.Colors

/-! # Executable edge-list enumerator with a proof in the original graph semantics -/

open SimpleGraph
namespace Count25
namespace TreeDP
variable {V : Type}

/-- Undirected interpretation of a labelled edge list. -/
def graph : List (V × V) → SimpleGraph V
  | [] => ⊥
  | e :: L => edge e.1 e.2 ⊔ graph L

def missing [DecidableEq V] (x y : V) : List (V × V) → Bool
  | [] => true
  | e :: L => decide (¬((x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1))) && missing x y L

def fresh [DecidableEq V] : List (V × V) → Bool
  | [] => true
  | e :: L => missing e.1 e.2 L && fresh L

theorem missing_sound [DecidableEq V] (x y : V) (L : List (V × V)) :
    missing x y L = true → ¬(graph L).Adj x y :=
  match L with
  | [] => fun _ h ↦ h
  | _e :: R => fun h hadj ↦
    have hm := Bool.and_eq_true_iff.mp h
    ((sup_adj _ _ _ _).mp hadj).elim
      (fun a ↦ (of_decide_eq_true hm.1) (((edge_adj _ _ _ _).mp a).1))
      (missing_sound x y R hm.2)

/-- Include or skip an edge; the include branch vanishes for a forced cycle. -/
def run (U : List V) (root : V) : List (V × V) → (V → ℕ) → ℕ
  | [], c => if U.all (fun v ↦ c v == c root) then 1 else 0
  | e :: L, c =>
    if c e.1 = c e.2 then run U root L c
    else run U root L c + run U root L (merge c e.1 e.2)

theorem base_run {F : SimpleGraph V} (U : List V) (root : V) (hU : ∀ x, x ∈ U)
    (hF : F.IsAcyclic) {c : V → ℕ} (hc : Rep F c) : run U root [] c = count F ⊥ :=
  have h : (U.all fun v ↦ c v == c root) = true ↔ F.Connected :=
    List.all_eq_true.trans (Iff.trans
      ⟨fun a x ↦ beq_iff_eq.mp (a x (hU x)),
        fun a x _ ↦ beq_iff_eq.mpr (a x)⟩ (rep_connected hc root).symm)
  if ha : (U.all fun v ↦ c v == c root) = true then
    (if_pos ha).trans (count_done hF (h.mp ha)).symm
  else
    (if_neg ha).trans (count_fail (mt h.mpr ha)).symm


theorem run_count [DecidableEq V] [Finite V]
    (U : List V) (root : V) (hU : ∀ x, x ∈ U)
    (L : List (V × V)) (hf : fresh L = true) {F : SimpleGraph V}
    (hF : F.IsAcyclic) {c : V → ℕ} (hc : Rep F c) :
    run U root L c = count F (graph L) :=
  match L with
  | [] => base_run U root hU hF hc
  | e :: R =>
    have h := Bool.and_eq_true_iff.mp hf
    have ih := run_count U root hU R h.2 hF hc
    if eq : c e.1 = c e.2 then
      (if_pos eq).trans (ih.trans (count_skip ((hc _ _).mpr eq) (graph R)).symm)
    else
      have nr : ¬ F.Reachable e.1 e.2 := mt (hc _ _).mp eq
      have na := missing_sound e.1 e.2 R h.1
      have ac := (isAcyclic_add_edge_iff_of_not_reachable _ _ nr).mpr hF
      have rep := merge_rep hc e.1 e.2 (fun he ↦ eq (congrArg c he))
      have incl := run_count U root hU R h.2 ac rep
      (if_neg eq).trans ((congrArg₂ Nat.add ih incl).trans (count_branch nr na).symm)

/-- Arbitrary number of vertices; no clique, maximum, or layering assumptions. -/
def eval {n : ℕ} (L : List (Fin (n+1) × Fin (n+1))) : ℕ :=
  run (List.finRange (n+1)) 0 L Fin.val

theorem eval_correct {n : ℕ} (L : List (Fin (n+1) × Fin (n+1))) (hf : fresh L = true) :
    tau (graph L) = eval L :=
  (count_start _).symm.trans (run_count (List.finRange (n+1)) 0
    (fun x ↦ List.mem_finRange x) L hf isAcyclic_bot rep_bot).symm

end TreeDP
end Count25
