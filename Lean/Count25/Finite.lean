import Count25.Layout

/-! # A finite w-only search space, including both endpoint types -/

open SimpleGraph
namespace Count25
namespace Layout

open Set Net

def dataNet (V : Type) [Finite V] (t : {p : SimpleGraph V × V × V // p.1.Connected}) : Net :=
  {V := V, G := t.val.1, o := t.val.2.1, z := t.val.2.2, conn := t.property}

theorem net_range (P : Net) {V : Type} [Finite V] (h : P.V = V) :
    P ∈ Set.range (dataNet V) :=
  have a : P ∈ Set.range (dataNet P.V) :=
    ⟨⟨(P.G,P.o,P.z),P.conn⟩,rfl⟩
  have f : ∀ T : Type, P.V = T → ∀ inst : Finite T, P ∈ Set.range (@dataNet T inst) :=
    fun _ e ↦ e ▸ fun _ ↦ a
  f V h _

def palette (w : ℕ) : Set Net :=
  ⋃ n ∈ (↑(Finset.range (2*w+3)) : Set ℕ), Set.range (dataNet (Fin n))

theorem palette_finite (w : ℕ) : (palette w).Finite :=
  (Finset.finite_toSet _).biUnion (fun _ _ ↦ Set.finite_range _)

theorem member_run {A : Net} {L : List Net} (h : A ∈ L) (c : Clean L) :
    A.Atom ∧ A.cost ≤ mass L :=
  match L with
  | [] => (List.not_mem_nil h).elim
  | B :: T => (List.mem_cons.mp h).elim
    (fun e ↦ (congrArg (fun X : Net ↦ X.Atom ∧ X.cost ≤ mass (B :: T)) e).mpr
      ⟨c.1,Nat.le_add_right _ _⟩)
    (fun m ↦
      let a := member_run m c.2.2
      ⟨a.1,a.2.trans (Nat.le_add_left _ _)⟩)

theorem in_palette {w : ℕ} {L : List Net} (c : Clean L) (lab : Labelled L) (e : mass L = w)
    (A : Net) (h : A ∈ L) : A ∈ palette w :=
  have a := member_run h c
  have bound := (A.atom_size a.1).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (a.2.trans_eq e)) 2)
  Set.mem_iUnion₂.mpr ⟨Nat.card A.V, Finset.mem_range.mpr (Nat.lt_succ_of_le bound),
    net_range A (lab A h)⟩

def codes (w : ℕ) : ℕ → Set (List Net)
  | 0 => {[]}
  | n+1 => insert [] (Set.image2 List.cons (palette w) (codes w n))

theorem codes_finite (w n : ℕ) : (codes w n).Finite :=
  match n with
  | 0 => Set.finite_singleton _
  | t+1 => ((palette_finite w).image2 List.cons (codes_finite w t)).insert []

theorem in_codes (w n : ℕ) (L : List Net) (h : L.length ≤ n)
    (ok : ∀ A ∈ L, A ∈ palette w) : L ∈ codes w n :=
  match n,L with
  | 0,[] => Set.mem_singleton _
  | _+1,[] => Set.mem_insert _ _
  | 0,_ :: _ => (Nat.not_succ_le_zero _ h).elim
  | t+1,A :: T => Set.mem_insert_iff.mpr (.inr (Set.mem_image2.mpr
    ⟨A,ok A List.mem_cons_self,T,
      in_codes w t T (Nat.le_of_succ_le_succ h)
        (fun a m ↦ ok a (List.mem_cons_of_mem A m)),rfl⟩))

theorem template_in {L : List Net} {w r : ℕ} (h : Template w r L) : L ∈ codes w w :=
  in_codes w w L ((length_le L h.1).trans_eq h.2.2.1) (in_palette h.1 h.2.1 h.2.2.1)

theorem templates_finite (w r : ℕ) : {L | Template w r L}.Finite :=
  (codes_finite w w).subset (fun _ h ↦ template_in h)

end Layout
end Count25
