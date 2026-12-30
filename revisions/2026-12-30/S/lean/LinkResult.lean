import LinkBest
open G32Address G32.Cost Count25 Count25.Layout Count25.Rule Steps32 SimpleGraph
namespace Link32
noncomputable section
variable {w d r : ℕ} {a b : Address w} {Y : Code w}

/-- A test on the returned data, without another graph optimization. -/
def testRow (u : Row w) (x : Fin u.z.M.length → ℕ) :=
  match u.z.result with
  | some (S,_) => (check S x).val
  | none => false

theorem test_iff (m : passed b d r) (x : Fin (indices b).length → ℕ) :
    testRow (one b d r).val x = true ↔
    Steps32.Family (tailOf b).length d (layers b) (marks (indices b)) (network b) x := by
  obtain ⟨⟨S,t⟩,e⟩ := Option.isSome_iff_exists.mp m
  unfold testRow
  rw [e]
  exact family_readback _ _ _ _ (limits b).1 _ _ e x

theorem full_system (m : passed b d r) (f : Rel Y b) :
    (∀ u, Member Y d u ↔ Signs Y.1 (flags Y.2) (vec u) ∧
      testRow (one b d r).val (G32.extra (flags Y.2) (vec u) ∘ f.slots.f) = true) ∧
    ∀ x, testRow (one b d r).val x = true →
      ∃ u, Member Y d u ∧ x = G32.extra (flags Y.2) (vec u) ∘ f.slots.f := by
  constructor
  · intro u
    erw [test_iff m]
    exact member_eq f d u
  · intro x h
    exact vector_member f d ((test_iff m x).mp h)

theorem paired_rel (p : Paired a b) (e : G32Address.decode a = some Y) :
    Nonempty (Rel Y b) := by
  rcases relate p with ⟨t,_⟩|⟨Z,t,_,f⟩
  · rw [e] at t; contradiction
  obtain rfl := Option.some.inj (t.symm.trans e)
  exact f

theorem all_rows (hd : 3 ≤ d) (hr : 4 ≤ r) (u : Row w) (m : u ∈ (scan w d r).val.2) :
    u = (one u.a d r).val ∧ passed u.a d r ∧
    ∃ a Y, (a,some Y) ∈ G32Address.run w ∧ Paired a u.a ∧
      Y ∈ answers w d r ∧ Nonempty (Rel Y u.a) := by
  obtain ⟨v,t,h,_⟩ := (ties ..).mp m
  obtain ⟨a,s,p⟩ := pair_left v
  have z := (winner_iff p s v hd hr).mp (t ▸ m : (one u.a d r).val ∈ (scan w d r).val.2)
  obtain ⟨Y,e,q⟩ := from_winner hd _ z
  refine ⟨t,?_,a,Y,((run_spec w).2.2 _ _).mpr ⟨scheduled.mp s,e⟩,p,q,paired_rel p e⟩
  exact (accepted_iff p d hr).mpr ⟨Y,e,(Finset.mem_filter.mp q).1⟩

theorem all_answers (hd : 3 ≤ d) (hr : 4 ≤ r) (q : Y ∈ answers w d r) :
    ∃ a b Z, (a,some Z) ∈ G32Address.run w ∧ Paired a b ∧
      (one b d r).val ∈ (scan w d r).val.2 ∧ Equivalent Z Y ∧ Nonempty (Rel Z b) ∧
      ∀ d' u, (Member Z d' u ↔ Member Y d' u) ∧ (expand Z u).Same (expand Y u) := by
  obtain ⟨a,t,Z,e,k,f⟩ := all_ties hd q
  have s := (accepts.mp (Finset.mem_filter.mp t).1).1
  obtain ⟨b,v,p⟩ := pair_right (scheduled.mpr s)
  exact ⟨a,b,Z,((run_spec w).2.2 _ _).mpr ⟨s,e⟩,p,
    (winner_iff p (scheduled.mpr s) v hd hr).mpr t,k,paired_rel p e,f⟩

/-- Semantic interpretation of a scanned description with its actual
    marked-coordinate array. The witness in the segmented domain may vary. -/
def represents {V : Type} (d r : ℕ) (b : Address w) (G : SimpleGraph V) :=
  ∃ a Y, (a,some Y) ∈ G32Address.run w ∧ Paired a b ∧
    ∃ (f : Rel Y b) (u : Lengths w), Signs Y.1 (flags Y.2) (vec u) ∧
      testRow (one b d r).val (G32.extra (flags Y.2) (vec u) ∘ f.slots.f) = true ∧
      Nonempty ((expand Y u).G ≃g G)

theorem classification (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r)
    {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ (tau G : ℚ) = (scan w d r).val.1 ↔
      ∃ b : Address w, (one b d r).val ∈ (scan w d r).val.2 ∧ represents d r b G := by
  rw [computed_best _ hd hr,Nat.cast_inj,Rule.exact hd hr]
  constructor
  · rintro ⟨Y,q,u,v,⟨e⟩⟩
    obtain ⟨a,b,Z,h,p,m,_,⟨f⟩,c⟩ := all_answers hd hr q
    have k : passed b d r := ((ties ..).mp m).2.2.1
    obtain ⟨g,_,_⟩ := (c d u).2
    have z := ((full_system k f).1 u).mp ((c d u).1.mpr v)
    exact ⟨b,m,a,Z,h,p,f,u,z.1,z.2,⟨g.trans e⟩⟩
  · rintro ⟨b,m,a,Y,h,p,f,u,t,z,e⟩
    obtain ⟨s,q⟩ := ((run_spec w).2.2 _ _).mp h
    obtain ⟨v,_,k,_⟩ := (ties ..).mp m
    have y := (winner_iff p (scheduled.mpr s) v hd hr).mp m
    obtain ⟨Z,x,c⟩ := from_winner hd _ y
    obtain rfl := Option.some.inj (x.symm.trans q)
    exact ⟨_,c,u,((full_system (b := b) (d := d) (r := r) k f).1 _).mpr ⟨t,z⟩,e⟩

theorem complete (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (scan w d r).ops ≤ count w * (2020*G32Algo.unitBudget (4*w+2) (w+1)) ∧
    (scan w d r).val.1 = (best w d r : ℚ) ∧
    ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Admissible w d r G ∧ (tau G : ℚ) = (scan w d r).val.1 ↔
        ∃ b : Address w, (one b d r).val ∈ (scan w d r).val.2 ∧ represents d r b G :=
  ⟨total ..,computed_best _ hd hr,fun G => classification w hd hr G⟩
end
end Link32
