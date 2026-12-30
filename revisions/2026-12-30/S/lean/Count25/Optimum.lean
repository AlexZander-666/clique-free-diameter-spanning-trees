import Count25.Front

/-! # All optimizers as a finite union of exact length families -/

open SimpleGraph
namespace Count25
namespace Layout

open Net

variable {V : Type} [Finite V] {G : SimpleGraph V} {w d r : ℕ}

/-- Finite selection by one witness per template. -/
noncomputable def feasible (w d r : ℕ) : Finset (List Net) :=
  ((templates_finite w r).subset
    (show {L | Template w r L ∧ Fits L (trial L d) d} ⊆ {L | Template w r L}
      from fun _ h ↦ h.1)).toFinset

theorem feasible_iff {L : List Net} :
    L ∈ feasible w d r ↔ Template w r L ∧ Fits L (trial L d) d :=
  Set.Finite.mem_toFinset _

noncomputable def optimum (w d r : ℕ) : ℕ := (feasible w d r).sup weight

def Returns (w d r : ℕ) (L : List Net) : Prop :=
  L ∈ feasible w d r ∧ weight L = optimum w d r

theorem in_feasible {L : List Net} {x : Vec} (c : Template w r L) (h : Fits L x d) :
    L ∈ feasible w d r :=
  feasible_iff.mpr ⟨c,(fits_trial L d).mp ⟨x,h⟩⟩

theorem upper (a : Admissible w d r G) : tau G ≤ optimum w d r :=
  let ⟨_,_,c,h,_,e⟩ := complete a
  e.trans_le (Finset.le_sup (f := weight) (in_feasible c h))

theorem winners (a : Admissible w d r G) :
    tau G = optimum w d r ↔
    ∃ L x, Returns w d r L ∧ Fits L x d ∧ Nonempty ((build L x).G ≃g G) :=
  ⟨fun e ↦
     let ⟨L,x,c,h,f,t⟩ := complete a
     ⟨L,x,⟨in_feasible c h,t.symm.trans e⟩,h,f⟩,
   fun ⟨L,x,c,_,⟨iso⟩⟩ ↦ (tau_iso iso).symm.trans ((build_weight L x).trans c.2)⟩

theorem returned_sound {L : List Net} {x : Vec} (hd : 3 ≤ d) (hr : 4 ≤ r)
    (c : Returns w d r L) (h : Fits L x d) :
    Admissible w d r (build L x).G ∧ tau (build L x).G = optimum w d r :=
  have t := (feasible_iff.mp c.1).1
  have s := sound hd hr t.1 t.2.2.1 t.2.2.2 h
  ⟨s.1,s.2.trans c.2⟩

theorem attained_of_nonempty (hd : 3 ≤ d) (hr : 4 ≤ r)
    (ne : (feasible w d r).Nonempty) :
    ∃ P : Net, Admissible w d r P.G ∧ tau P.G = optimum w d r :=
  let ⟨L,m,e⟩ := (feasible w d r).exists_mem_eq_sup ne weight
  ⟨build L (trial L d),returned_sound hd hr ⟨m,e.symm⟩ (feasible_iff.mp m).2⟩

end Layout
end Count25
