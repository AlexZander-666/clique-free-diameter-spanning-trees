import Count25.TreeDP

/-! # Connected components represented by vertex labels -/

open SimpleGraph
namespace Count25
namespace TreeDP

variable {V : Type} {G : SimpleGraph V} {c : V → ℕ}

/-- Exact agreement of component labels with the graph-theoretic reachability relation. -/
def Rep (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  ∀ x y, G.Reachable x y ↔ c x = c y

/-- Joining two components replaces every copy of the second label, not just one vertex. -/
def merge (c : V → ℕ) (u v x : V) : ℕ := if c x = c v then c u else c x

theorem merge_cases {u v x y : V} (h : merge c u v x = merge c u v y) :
    c x = c y ∨ (c x = c u ∧ c y = c v) ∨ (c x = c v ∧ c y = c u) := by
  grind [merge]

theorem constant_walk (h : ∀ ⦃x y⦄, G.Adj x y → c x = c y) {x y : V}
    (p : G.Walk x y) : c x = c y :=
  match p with
  | .nil => rfl
  | .cons e w => (h e).trans (constant_walk h w)

theorem edge_endpoints {u v : V} (hne : u ≠ v) : (G ⊔ edge u v).Adj u v :=
  (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩))

theorem merge_const (hc : Rep G c) (u v : V) :
    ∀ ⦃x y⦄, (G ⊔ edge u v).Adj x y → merge c u v x = merge c u v y :=
  have same : merge c u v u = merge c u v v :=
    (ite_self (c u)).trans (if_pos (Eq.refl (c v))).symm
  fun x y h ↦ ((sup_adj _ _ _ _).mp h).elim
    (fun a ↦ congrArg (fun t ↦ if t = c v then c u else t)
      ((hc x y).mp a.reachable))
    (fun a ↦ ((edge_adj _ _ _ _).mp a).1.elim
      (fun ⟨hx,hy⟩ ↦ (congrArg (merge c u v) hx).trans
        (same.trans (congrArg (merge c u v) hy).symm))
      (fun ⟨hx,hy⟩ ↦ (congrArg (merge c u v) hx).trans
        (same.symm.trans (congrArg (merge c u v) hy).symm)))

theorem merge_rep (hc : Rep G c) (u v : V) (hne : u ≠ v) :
    Rep (G ⊔ edge u v) (merge c u v) :=
  have lift : ∀ {x y}, c x = c y → (G ⊔ edge u v).Reachable x y :=
    fun {x y} h ↦ ((hc x y).mpr h).mono le_sup_left
  have step : (G ⊔ edge u v).Reachable u v := (edge_endpoints hne).reachable
  fun _ _ ↦
    ⟨fun ⟨p⟩ ↦ constant_walk (merge_const hc u v) p,
     fun h ↦ (merge_cases h).elim (fun a ↦ lift a)
      (fun e ↦ e.elim
        (fun ⟨a,b⟩ ↦ (lift a).trans (step.trans (lift b.symm)))
        (fun ⟨a,b⟩ ↦ (lift a).trans (step.symm.trans (lift b.symm))))⟩

theorem rep_bot {n : ℕ} : Rep (⊥ : SimpleGraph (Fin n)) Fin.val :=
  fun _ _ ↦ reachable_bot.trans Fin.ext_iff

theorem rep_connected (hc : Rep G c) (root : V) :
    G.Connected ↔ ∀ x, c x = c root :=
  have : Nonempty V := ⟨root⟩
  ⟨fun h x ↦ (hc x root).mp (h x root),
    fun all ↦ ⟨fun x y ↦ (hc x y).mpr ((all x).trans (all y).symm)⟩⟩

end TreeDP
end Count25
