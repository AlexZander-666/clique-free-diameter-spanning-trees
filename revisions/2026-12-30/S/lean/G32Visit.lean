import G32Positions
open Count25 Count25.Rule G32.Cost
namespace G32Address
/-- Explicit finite input list. No oracle for eligible graphs or codes. -/
def words (q : ℕ) : (n : ℕ) → List (Fin n → Fin q)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange q ×ˢ words q n).map
    fun p => Fin.cons (α := fun _ => Fin q) p.1 p.2

theorem words_once (q n : ℕ) : (words q n).Nodup ∧ ∀ f, f ∈ words q n := by
  induction n with
  | zero =>
    refine ⟨List.nodup_singleton _,fun f => List.mem_singleton.mpr ?_⟩
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [words]
    constructor
    · exact List.Nodup.map (fun _ _ h => Prod.ext (Fin.cons_inj.mp h).1 (Fin.cons_inj.mp h).2)
        ((List.nodup_finRange _).product ih.1)
    · intro f
      exact List.mem_map.mpr ⟨(f 0,Fin.tail f),
        List.mem_product.mpr ⟨List.mem_finRange _,ih.2 _⟩,Fin.cons_self_tail f⟩

def schedule (w : ℕ) : List (Address w) :=
  if w = 0 then [pathAddr w] else
    ((List.finRange 2 ×ˢ List.finRange 3) ×ˢ words 4 (w-1)) ×ˢ words 2 (edgeCap w)

def run (w : ℕ) := (schedule w).map fun a => (a,decode a)

theorem schedule_once (w : ℕ) :
    (schedule w).Nodup ∧ (schedule w).toFinset = inputs w := by
  rw [schedule,inputs]
  split
  · simp
  · refine ⟨(((List.nodup_finRange _).product (List.nodup_finRange _)).product
      (words_once _ _).1).product (words_once _ _).1,?_⟩
    ext ⟨⟨⟨i,j⟩,s⟩,b⟩
    simp [List.mem_product,(words_once _ _).2]

theorem run_spec (w : ℕ) :
    ((run w).map Prod.fst).Nodup ∧
    (run w).length = (if w = 0 then 1 else 6 * 4^(w-1) * 2^edgeCap w) ∧
    (∀ a y, (a,y) ∈ run w ↔ a ∈ inputs w ∧ decode a = y) := by
  obtain ⟨n,h⟩ := schedule_once w
  refine ⟨by simpa [run,Function.comp_def] using n,?_,?_⟩
  · rw [run,List.length_map,← List.toFinset_card_of_nodup n,h,← Finset.length_toList]
    exact (visits w).2.2
  · intro a y
    rw [← h,List.mem_toFinset,run,List.mem_map]
    exact ⟨fun ⟨t,m,e⟩ => by cases e; exact ⟨m,rfl⟩,
      fun ⟨m,e⟩ => ⟨a,m,congrArg (a,·) e⟩⟩

theorem run_accepts {w d r : ℕ} (a : Address w) :
    a ∈ accepted w d r ↔ ∃ Y, (a,some Y) ∈ run w ∧ Eligible w d r Y := by
  simp only [accepted,Finset.mem_filter,(run_spec w).2.2]
  exact ⟨fun ⟨p,Y,h,t⟩ => ⟨Y,⟨p,h⟩,t⟩,fun ⟨Y,⟨p,h⟩,t⟩ => ⟨p,Y,h,t⟩⟩

theorem run_equivalence {w r : ℕ} {Z : Code w} (h : Kept r Z) :
    ∃ a Y, (a,some Y) ∈ run w ∧ Kept r Y ∧ Equivalent Y Z ∧
      Layout.weight Y.1 = Layout.weight Z.1 ∧
      ∀ d u, (Member Y d u ↔ Member Z d u) ∧ (expand Y u).Same (expand Z u) := by
  obtain ⟨a,m,Y,e,q⟩ := kept_cover h
  exact ⟨a,Y,((run_spec w).2.2 _ _).mpr ⟨m,e⟩,q⟩
end G32Address
