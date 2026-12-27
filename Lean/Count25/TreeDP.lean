import Count25.Graph

/-! # Exact recurrence for a forest and a list of remaining edges -/

open SimpleGraph
namespace Count25
namespace TreeDP
variable {V : Type} {F R T : SimpleGraph V} {u v : V}

/-- An extension is an actual spanning tree, with F forced and R optional. -/
def extSet (F R : SimpleGraph V) : Set (SimpleGraph V) :=
  {T | F ≤ T ∧ T ≤ F ⊔ R ∧ T.IsTree}

noncomputable def count (F R : SimpleGraph V) := (extSet F R).ncard

theorem count_start (R : SimpleGraph V) : count ⊥ R = tau R :=
  have e : extSet ⊥ R = Trees R := Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2.1.trans_eq (bot_sup_eq _),h.2.2⟩,
     fun h ↦ ⟨bot_le,h.1.trans_eq (bot_sup_eq _).symm,h.2⟩⟩
  congrArg Set.ncard e

theorem count_done (hF : F.IsAcyclic) (hc : F.Connected) : count F ⊥ = 1 :=
  have e : extSet F ⊥ = {F} := Set.ext fun _ ↦
    ⟨fun h ↦ le_antisymm (h.2.1.trans_eq (sup_bot_eq _)) h.1,
      fun eq ↦ (congrArg (· ∈ extSet F ⊥) (Set.mem_singleton_iff.mp eq)).mpr
        ⟨le_rfl,le_sup_left,⟨hc,hF⟩⟩⟩
  (congrArg Set.ncard e).trans (Set.ncard_singleton _)

theorem count_fail (hc : ¬F.Connected) : count F ⊥ = 0 :=
  have e : extSet F ⊥ = ∅ := Set.ext fun _ ↦
    ⟨fun h ↦ (hc (h.2.2.connected.mono (h.2.1.trans_eq (sup_bot_eq _)))).elim,
      fun bad ↦ False.elim bad⟩
  (congrArg Set.ncard e).trans (Set.ncard_empty _)

/-- If an extension avoids the first edge, it is already in the smaller ambient graph. -/
theorem skip_le (h : T ≤ F ⊔ (edge u v ⊔ R))
    (hn : ¬edge u v ≤ T) : T ≤ F ⊔ R :=
  fun {_ _} e ↦ (sup_adj _ _ _ _).mpr (((sup_adj _ _ _ _).mp (h e)).elim
    Or.inl fun er ↦ ((sup_adj _ _ _ _).mp er).elim
      (fun on ↦
        have uv : T.Adj u v :=
          ((edge_adj _ _ _ _).mp on).1.elim
            (fun ⟨hx,hy⟩ ↦ (congrArg₂ T.Adj hx hy).mp e)
            (fun ⟨hx,hy⟩ ↦ ((congrArg₂ T.Adj hx hy).mp e).symm)
        (hn ((edge_le_iff T).mpr (.inr uv))).elim)
      Or.inr)

theorem decompose (F R : SimpleGraph V) (u v : V) :
    extSet F (edge u v ⊔ R) = extSet F R ∪ extSet (F ⊔ edge u v) R :=
  have mono : F ⊔ R ≤ F ⊔ (edge u v ⊔ R) := sup_le_sup_left le_sup_right F
  Set.ext fun T ↦
    ⟨fun h ↦ (Classical.em (edge u v ≤ T)).elim
      (fun ht ↦ Or.inr ⟨sup_le h.1 ht,h.2.1.trans_eq (sup_assoc _ _ _).symm,h.2.2⟩)
      (fun ht ↦ Or.inl ⟨h.1,skip_le h.2.1 ht,h.2.2⟩),
     fun h ↦ h.elim
       (fun a ↦ ⟨a.1,a.2.1.trans mono,a.2.2⟩)
       (fun a ↦ ⟨le_sup_left.trans a.1,a.2.1.trans_eq (sup_assoc _ _ _),a.2.2⟩)⟩

/-- A redundant edge can never create a new extension of the forced forest. -/
theorem count_skip (h : F.Reachable u v) (R : SimpleGraph V) :
    count F (edge u v ⊔ R) = count F R :=
  have sub : extSet (F ⊔ edge u v) R ⊆ extSet F R :=
    fun _ a ↦
      have hf := (isAcyclic_sup_fromEdgeSet_iff.mp (a.2.2.isAcyclic.anti a.1)).2 h
      have he : F ⊔ edge u v = F := sup_eq_left.mpr ((edge_le_iff F).mpr hf)
      (congrArg (fun G ↦ _ ∈ extSet G R) he).mp a
  congrArg Set.ncard ((decompose F R u v).trans (Set.union_eq_self_of_subset_right sub))

/-- A new, independent edge splits the tree family into two disjoint classes. -/
theorem count_branch [Finite V] (h : ¬F.Reachable u v) (hr : ¬R.Adj u v) :
    count F (edge u v ⊔ R) = count F R + count (F ⊔ edge u v) R :=
  have disj : Disjoint (extSet F R) (extSet (F ⊔ edge u v) R) :=
    Set.disjoint_left.mpr fun _ a b ↦
      have e : edge u v ≤ F ⊔ R := le_sup_right.trans (b.1.trans a.2.1)
      ((edge_le_iff _).mp e).elim
        (fun eq ↦ h ((congrArg (F.Reachable u) eq).mp (.refl _)))
        (fun ha ↦ ((sup_adj _ _ _ _).mp ha).elim (fun t ↦ h t.reachable) hr)
  (congrArg Set.ncard (decompose F R u v)).trans (Set.ncard_union_eq disj)

end TreeDP
end Count25
