import Domain

open Count25 Count25.TreeDP Trees32 SimpleGraph G32.Hit
namespace G32Cover
variable {n : ℕ} {l : Lv n} {k r : ℕ} {D : Ed n}

/-- Every deletion has a private forbidden clique. These checks involve only
    vertex clauses and the given row, never the search space of subgraphs. -/
def witness (B I : List (Ed n)) (D : Ed n) : Bool :=
  (B.all fun C => D.any fun e => decide (e ∈ C)) &&
  (I.all fun J => J.any fun e => decide (e ∉ D)) &&
  (D.all fun e => B.any fun C => decide (e ∈ C) &&
    D.all fun f => decide (f ∈ C → f = e))

def tests (l : Lv n) (k : ℕ) (xs : List (Row n)) : Bool :=
  xs.all fun p => witness (blocks l k) (incoming l) p.1

theorem witness_spec (hl : Root l) (hw : witness (blocks l k) (incoming l) D = true)
    (le : k ≤ r) (use : r = k ∨ D = []) :
    (∀ e ∈ D, Fits l e) ∧ Legal l r (piece l D) ∧ surviving l r D.toFinset := by
  simp only [witness,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨h,p⟩,priv⟩ := hw
  have hc : hits (clauses l k) D.toFinset := by
    intro C m
    obtain ⟨B,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,d,t⟩ := h B b
    exact ⟨e,List.mem_toFinset.mpr t,List.mem_toFinset.mpr d⟩
  have hp : prevOK (needs l) D.toFinset := by
    intro I m
    obtain ⟨J,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,a,b⟩ := p J j
    exact ⟨e,List.mem_toFinset.mpr a,fun t => b (List.mem_toFinset.mp t)⟩
  have hr := clique.mp (CliqueFree.mono le (clique.mpr hc))
  refine ⟨?_,(legal hl).mpr ⟨hr,hp⟩,(predecessor _ _ _).mpr ⟨hr,hp,?_⟩⟩
  · intro e he
    obtain ⟨B,b,m,_⟩ := priv e he
    exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp b).2 e m)
  · intro F s f _
    apply Finset.Subset.antisymm s
    intro e he
    rcases use with rfl|rfl
    · obtain ⟨B,b,_,t⟩ := priv e (List.mem_toFinset.mp he)
      obtain ⟨a,x,y⟩ := f _ (List.mem_map.mpr ⟨_,b,rfl⟩)
      exact (t a (List.mem_toFinset.mp (s y)) (List.mem_toFinset.mp x)) ▸ y
    · simp at he

def cuts (xs : List (Row n)) := xs.map fun p => p.1.toFinset
def labelled (xs : List (Row n)) := (entries xs).map graph

structure ExactCell (l : Lv n) (r : ℕ) (xs : List (Row n)) (b c t : ℕ) (W : List (Ed n)) : Prop where
  table : cell l xs b c t W
  cover : ∀ G, Legal l r G → ∃ E ∈ entries xs, G ≤ graph E
  deletions : ∀ F, surviving l r F ↔ F ∈ cuts xs
  frequency : (cuts xs).toFinset.card = c
  maximal : ∀ G, MaximalGraph l r G ↔ G ∈ labelled xs
  count : (labelled xs).Nodup ∧ (labelled xs).length = c
  scores : ∀ a : V n, let s := G32Algo.scorePass (detScore a) (entries xs);
                       s.b = (b : ℤ) ∧ s.count = c ∧ s.ties = W.toFinset ∧ s.ties.card = t
  winners : ∀ G, (MaximalGraph l r G ∧ tau G = b) ↔ G ∈ W.map graph
  ties : (W.map graph).Nodup ∧ (W.map graph).length = t

end G32Cover
