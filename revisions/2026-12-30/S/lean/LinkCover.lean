import LinkFamily
import LinkScan
open G32Address G32.Cost Count25 Count25.Layout Count25.Rule Steps32 SimpleGraph
namespace Link32
noncomputable section
variable {w : ℕ} {a b : Address w} {Y : Code w}

def Paired (a b : Address w) :=
  a.1 = b.1 ∧ Match (tailOf a) (limits a).1 a.2 b.2

theorem pair_zero : Paired (pathAddr 0) (pathAddr 0) := by
  refine ⟨rfl,?_⟩
  unfold Match
  ext i j
  have h : ∀ u v : Fin 2,
      (G32Address.graph [0] [1]).Adj u v ↔ (boardG [0] (pathAddr 0).2).Adj u v := by
    have u : (G32Address.graph [0] [1]).Adj 0 1 := by decide
    have v : (boardG [0] (pathAddr 0).2).Adj 0 1 := by
      change Steps32.link _ _ _ = true; decide
    exact Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨iff_of_false (fun a => a.ne rfl) (fun a => a.ne rfl),iff_of_true u v⟩,
      Fin.forall_fin_two.mpr ⟨iff_of_true u.symm v.symm,iff_of_false (fun a => a.ne rfl) (fun a => a.ne rfl)⟩⟩
  exact h i j

theorem pair_right (u : a ∈ schedule w) : ∃ b ∈ schedule w, Paired a b := by
  by_cases z : w = 0
  · subst w
    obtain rfl := ((visits_once 0).2.2 _).mp u rfl
    exact ⟨_,u,pair_zero⟩
  obtain ⟨B,e⟩ := (both_images _ (limits a).1 (limits a).2.1).1 a.2
  exact ⟨replace a B,(replace_ok u B (fun h => (z h).elim)).1,rfl,e⟩

theorem pair_left (u : b ∈ schedule w) : ∃ a ∈ schedule w, Paired a b := by
  by_cases z : w = 0
  · subst w
    obtain rfl := ((visits_once 0).2.2 _).mp u rfl
    exact ⟨_,u,pair_zero⟩
  obtain ⟨A,e⟩ := (both_images _ (limits b).1 (limits b).2.1).2 b.2
  exact ⟨replace b A,(replace_ok u A (fun h => (z h).elim)).1,rfl,e⟩

abbrev layers (a : Address w) := (levels (w+(tailOf a).length) (tailOf a)).val
abbrev network (a : Address w) := boardG (tailOf a) a.2
abbrev indices (a : Address w) := (markScan (tailOf a) 0 0).val
abbrev ValidBoard (a : Address w) := Layered (network a) 0 (layers a)
abbrev Rel (Y : Code w) (b : Address w) :=
  Alignment Y (tailOf b).length (layers b) (indices b) (network b)

theorem match_iso {L : List ℕ} {hw : L.sum = w} {A B : Steps32.Bits w}
    (h : Match L hw A B) :
    ∃ e : G32Address.graph L (List.ofFn A) ≃g boardG L B,
      e 0 = 0 ∧ ∀ i, (levels _ L).val (e i) = lev L i := by
  unfold Match at h
  rw [h]
  exact ⟨Iso.comap (number L hw) _,rfl,level_number L hw⟩

theorem prepare_align (a : Address w) (B : Steps32.Bits w)
    (h : Match (tailOf a) (limits a).1 a.2 B) :
    (G32Address.decode a = none ∧ ¬ValidBoard (replace a B)) ∨
    ∃ Y, G32Address.decode a = some Y ∧ ValidBoard (replace a B) ∧ Nonempty (Rel Y (replace a B)) := by
  let b := replace a B
  let L := tailOf a
  let H := G32Address.graph L (List.ofFn a.2)
  obtain ⟨e,o,t⟩ := match_iso h
  have l : Layered H 0 (lev L) ↔ ValidBoard b := by
    rw [ValidBoard,lay_dist,lay_dist]
    constructor
    · rintro ⟨c,g⟩
      refine ⟨e.connected_iff.mp c,fun j => ?_⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ((congrArg (fun z => (network b).dist z (e i)) o).symm.trans
        (metric_iso e c 0 i)).trans ((g i).trans (t i).symm)
    · rintro ⟨c,g⟩
      have u := e.connected_iff.mpr c
      refine ⟨u,fun i => ?_⟩
      exact ((metric_iso e u 0 i).symm.trans
        (congrArg (fun z => (network b).dist z (e i)) o)).trans ((g _).trans (t i))
  have z := decode_join a
  unfold piece at z
  split at z
  next v =>
    cases d : G32Address.decode a with
    | none => rw [d] at z; contradiction
    | some Y =>
      rw [d] at z
      let P : Net := ⟨Ix L,H,0,last L,v.connected⟩
      have r : P.Same (compressed Y.1 (flags Y.2)) := z
      have ht := r.ht
      obtain ⟨f,g,_⟩ := r
      refine .inr ⟨Y,rfl,l.mp v,⟨numbering _ _ _ (scan_marks (a := a) d),e.symm.trans f,?_,?_,(decode_sound d).1⟩⟩
      · exact ht.symm.trans ((v.dist _).trans (end_level L))
      · intro i
        let Q := compressed Y.1 (flags Y.2)
        have u := (metric_iso f P.conn P.o (e.symm i))
        refine (congrArg (fun x => Q.G.dist x (f (e.symm i))) g.symm).trans (u.trans ?_)
        exact (v.dist _).trans ((t _).symm.trans (congrArg (layers b) (e.apply_symm_apply i)))
  next v =>
    cases d : G32Address.decode a with
    | none => exact .inl ⟨rfl,fun t => v (l.mpr t)⟩
    | some Y => rw [d] at z; contradiction

theorem relate (p : Paired a b) :
    (G32Address.decode a = none ∧ ¬ValidBoard b) ∨
    ∃ Y, G32Address.decode a = some Y ∧ ValidBoard b ∧ Nonempty (Rel Y b) := by
  obtain ⟨u,B⟩ := b
  obtain ⟨e,h⟩ := p
  change a.1 = u at e
  subst u
  exact prepare_align a B h

theorem code_coverage {r : ℕ} (h : Kept r Y) :
    ∃ a b Z, (a,some Z) ∈ G32Address.run w ∧ b ∈ schedule w ∧ Paired a b ∧
      Kept r Z ∧ Equivalent Z Y ∧ Nonempty (Rel Z b) ∧
      tau (network b) = weight Y.1 ∧
      ∀ d u, (Member Z d u ↔ Member Y d u) ∧ (expand Z u).Same (expand Y u) := by
  obtain ⟨a,Z,m,k,e,s,v⟩ := run_equivalence h
  obtain ⟨n,d⟩ := ((run_spec w).2.2 _ _).mp m
  obtain ⟨b,t,p⟩ := pair_right (List.mem_toFinset.mp ((schedule_once w).2.symm ▸ n))
  rcases relate p with ⟨z,_⟩|⟨U,q,_,⟨f⟩⟩
  · rw [d] at z; contradiction
  obtain rfl := Option.some.inj (q.symm.trans d)
  exact ⟨a,b,_,m,t,p,k,e,⟨f⟩,(score_eq f).trans s,v⟩
end
end Link32
