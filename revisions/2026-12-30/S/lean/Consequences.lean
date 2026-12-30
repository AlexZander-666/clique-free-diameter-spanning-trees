import Tables
open Count25 Count25.Local Count25.TreeDP Trees32 SimpleGraph G32.Hit
namespace G32Cover
variable {n : ℕ} {l : Lv n} {r b c t : ℕ} {xs : List (Row n)} {W : List (Ed n)}

noncomputable def survivors (l : Lv n) (r : ℕ) : Finset (Del n) := by
  classical
  exact (solve (clauses l r)).filter (prevOK (needs l))

theorem exactCount (h : ExactCell l r xs b c t W) :
    survivors l r = (cuts xs).toFinset ∧ (survivors l r).card = c := by
  classical
  have e : survivors l r = (cuts xs).toFinset := by
    ext F
    rw [survivors,Finset.mem_filter,List.mem_toFinset]
    exact h.deletions F
  exact ⟨e,e ▸ h.frequency⟩

theorem actualMax (h : ExactCell l r xs b c t W) :
    (∀ G, Legal l r G → tau G ≤ b) ∧
    (∀ G, (Legal l r G ∧ tau G = b) ↔ G ∈ W.map graph) ∧
    (∃ G, Legal l r G ∧ tau G = b) := by
  have bound (G) (hg : Legal l r G) : tau G ≤ b := by
    obtain ⟨E,he,le⟩ := h.cover G hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ((Count25.Cover.mono le).trans_eq (rowSound _ _ h.table.1 p hp).2.2.1).trans
      (h.table.2.2.2.2.1 p hp)
  have iffWin (G) : (Legal l r G ∧ tau G = b) ↔ G ∈ W.map graph := by
    rw [← h.winners]
    refine ⟨fun a => ⟨⟨a.1,?_⟩,a.2⟩,fun m => ⟨m.1.1,m.2⟩⟩
    intro H hH le
    apply le_antisymm le
    intro u v e
    by_contra miss
    have lt := tau_strict hH.1.connected le e miss
    exact (not_lt_of_ge ((bound H hH).trans_eq a.2.symm)) lt
  have pos : 0 < (W.map graph).length := h.ties.2.symm ▸ h.table.2.2.2.2.2.2.2
  obtain ⟨G,g⟩ := List.length_pos_iff_exists_mem.mp pos
  exact ⟨bound,iffWin,G,(iffWin G).mpr g⟩

/-- Deleting one losing *record* leaves the same maximum and winner, but
    destroys coverage. No additional edge set is generated. -/
theorem omitLoss :
    cell l122 rows_122_4.tail 24 5 1 win_122_4 ∧
    surviving l122 4 ({(3,4)} : Del 4) ∧
    ({(3,4)} : Del 4) ∉ cuts rows_122_4.tail ∧
    ¬ ExactCell l122 4 rows_122_4.tail 24 5 1 win_122_4 := by
  have s := (exact_122_4.deletions {(3,4)}).mpr (by decide)
  have m : ({(3,4)} : Del 4) ∉ cuts rows_122_4.tail := by decide
  exact ⟨⟨check_122_4.1.2,by decide,by decide,rfl,by decide,rfl,rfl,by decide⟩,
    s,m,fun h => m ((h.deletions _).mp s)⟩

/-- The first noPrev leaf of B13: hitting its sole clique is insufficient. -/
theorem forced :
    hits (clauses l13 4) ({(0,1)} : Del 3) ∧
    ¬ prevOK (needs l13) ({(0,1)} : Del 3) := by
  constructor
  · have h : clauses l13 4 = [([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : Ed 3).toFinset] := rfl
    simp [hits,h]
  · intro ok
    have h : ({(0,1)} : Del 3) ∈ needs l13 := by decide
    obtain ⟨e,m,t⟩ := ok _ h
    exact t m

theorem threshold :
    ¬ surviving l13 4 ∅ ∧ ∀ r, 5 ≤ r → surviving l13 r ∅ := by
  constructor
  · rw [exact_13_4.deletions]
    decide
  · intro r hr
    rw [(exact_13_5 r hr).deletions]
    decide

end G32Cover
