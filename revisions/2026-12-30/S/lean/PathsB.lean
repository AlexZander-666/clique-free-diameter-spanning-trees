import Segment
namespace Bridge
open SimpleGraph Count25 Count25.Net Count25.Layout Orb
variable {d s m t : ℕ} {B : Band d} {P Q : Net}

theorem single (h : s ≤ d) (z : B.extra s = 0) : Nonempty (Part B point s s) :=
  ⟨fun _ => B.atRank s h,fun {u v} _ => (Fin.eq_zero u).trans (Fin.eq_zero v).symm,
   rfl,rfl,fun _ => ⟨le_rfl,le_rfl⟩,
   fun _ a b => ⟨point.o,uniqueAt rfl (le_antisymm b a) z⟩,
   fun _ _ => ⟨fun e => (e.ne rfl).elim,fun e => False.elim e⟩⟩

theorem edgePart (h : s+1 ≤ d) (z : Flat B s (s+1)) : Nonempty (Part B link s (s+1)) := by
  let f : Fin 2 → B.V := fun i => B.atRank (s+i.val) (by omega)
  have inj : Function.Injective f :=
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg (fun x : B.V => x.val.1) e))
  refine ⟨f,inj,rfl,rfl,fun i => ⟨Nat.le_add_right _ _,Nat.add_le_add_left
    (Nat.le_of_lt_succ (show (i : Fin 2).val < 2 from i.isLt)) _⟩,?_,?_⟩
  · intro v a b
    exact ⟨⟨v.val.1-s,by omega⟩,uniqueAt (Nat.add_sub_of_le a) rfl (z _ a b)⟩
  · change ∀ i j : Fin 2, B.G.Adj (f i) (f j) ↔ (TreeDP.graph linkEdges).Adj i j
    have e : B.G.Adj (f 0) (f 1) := .inl rfl
    exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simp,iff_of_true e link_adj⟩,
       Fin.forall_fin_two.mpr ⟨iff_of_true e.symm link_adj.symm,by simp⟩⟩

theorem extend (k : ℕ) (a : Nonempty (Part B P (s+k) t)) (z : Flat B s (s+k)) :
    Nonempty (Part B (P.extend k) s t) := by
  induction k generalizing s with
  | zero => exact a
  | succ k ih =>
    have bound := a.elim fun A => A.src.symm.trans_le (A.f P.o).property.1
    rw [show s+k.succ = s+1+k by omega] at a z
    exact join (edgePart (by omega) (fun i l r => z i l (by omega)))
      (ih a (fun i l r => z i (by omega) r)) (z _ (by omega) (by omega))

theorem terminal (x : Vec) (e : s+x 0 = d) (z : Flat B s d) :
    Nonempty (Part B (build [] x) s d) :=
  extend (x 0) (by rw [e]; exact single le_rfl B.right)
    (fun _ l r => z _ l (r.trans e.le))

theorem solo (x : Vec) (a : Nonempty (Part B P (x 0) m))
    (e : m+x 1 = d) (l : Flat B 0 (x 0)) (r : Flat B m d) :
    Nonempty ((build [P] x).G ≃g B.G) := by
  have b := join a (terminal (tail x) e r) (r m le_rfl (by omega))
  rw [← Nat.zero_add (x 0)] at b l
  exact whole (extend (x 0) b l)
end Bridge
