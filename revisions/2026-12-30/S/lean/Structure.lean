import Witness

open Count25 Count25.TreeDP Trees32 SimpleGraph G32.Hit
namespace G32Cover
variable {n : ℕ} {l : Lv n} {r k b c t : ℕ} {xs : List (Row n)} {W : List (Ed n)}

/-- A proof for arbitrary labelled G supplies the cover. Row tests supply
    the opposite direction, even for nonwinners. -/
theorem certify
    (cellOK : cell l xs b c t W) (hl : Root l) (hw : tests l k xs = true)
    (roof : ∀ G, Layered G 0 l → G.CliqueFree r → ∃ E ∈ entries xs, G ≤ graph E)
    (hr : k ≤ r) (use : r = k ∨ ∀ p ∈ xs, p.1 = []) :
    ExactCell l r xs b c t W := by
  have ok (p) (hp : p ∈ xs) :=
    witness_spec hl (List.all_eq_true.mp hw p hp) hr (use.imp_right fun h => h p hp)
  have link (p) (hp : p ∈ xs) := (rowSound _ _ cellOK.1 p hp).1
  have rel (p) (hp : p ∈ xs) : piece l p.1 = graph p.2.1 :=
    congrArg graph (link p hp)
  have lift (G) (h : Legal l r G) : ∃ p ∈ xs, G ≤ piece l p.1 := by
    obtain ⟨E,m,g⟩ := roof G h.1 h.2
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact ⟨p,hp,(rel p hp).symm ▸ g⟩
  have covered (F : Del n) (hf : surviving l r F) : F ∈ cuts xs := by
    obtain ⟨a,d,minimal⟩ := (predecessor _ _ _).mp hf
    have h : Legal l r (piece l F.toList) := (legal hl).mpr (by simpa using And.intro a d)
    obtain ⟨p,hp,z⟩ := lift _ h
    have sub : p.1.toFinset ⊆ F := by simpa using reversed (ok p hp).1 z
    obtain ⟨q,v⟩ := (legal hl).mp (ok p hp).2.1
    exact List.mem_map.mpr ⟨p,hp,minimal _ sub q v⟩
  have maxRow (p) (hp : p ∈ xs) : MaximalGraph l r (piece l p.1) := by
    refine ⟨(ok p hp).2.1,?_⟩
    intro H h le
    obtain ⟨q,hq,u⟩ := lift H h
    have sub := reversed (ok q hq).1 (le.trans u)
    have eq := antichain _ (ok q hq).2.2.1 (ok p hp).2.2.1 sub
    exact le_antisymm le (u.trans_eq (congrArg graph (same l eq)))
  have declared (G) : G ∈ labelled xs ↔ ∃ p ∈ xs, graph p.2.1 = G := by
    simp only [labelled,entries,List.map_map,List.mem_map,Function.comp_apply]
  have full (G) : MaximalGraph l r G ↔ G ∈ labelled xs := by
    rw [declared]
    constructor
    · intro h
      obtain ⟨p,hp,u⟩ := lift G h.1
      exact ⟨p,hp,((h.2 _ (ok p hp).2.1 u).trans (rel p hp)).symm⟩
    · rintro ⟨p,hp,rfl⟩
      rw [← rel p hp]
      exact maxRow p hp
  have ne := cellOK.2.2.1
  have distinct := List.Nodup.of_map _ ne
  have inj := (List.nodup_map_iff_inj_on distinct).mp ne
  have nd : (cuts xs).Nodup := by
    apply distinct.map_on
    intro p hp q hq e
    exact inj p hp q hq (((link p hp).symm.trans (same l e)).trans (link q hq))
  have simple : (labelled xs).Nodup := by
    apply ne.map_on
    intro E m F f eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp f
    have h := ((rel p hp).trans eq).trans (rel q hq).symm
    have sub := reversed (ok q hq).1 h.le
    have rev := reversed (ok p hp).1 h.ge
    exact ((link p hp).symm.trans (same l (Finset.Subset.antisymm rev sub))).trans (link q hq)
  have cs := cellOK
  obtain ⟨_,_,_,len,_,win,sz,_⟩ := cs
  refine ⟨cellOK,fun G h => roof G h.1 h.2,?_,?_,full,⟨simple,?_⟩,cellPass cellOK,?_,?_⟩
  · intro F
    refine ⟨covered F,?_⟩
    intro m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact (ok p hp).2.2
  · rw [List.toFinset_card_of_nodup nd,cuts,List.length_map,len]
  · simp only [labelled,entries,List.length_map,len]
  · intro G
    rw [full,declared,← win,entries,List.map_map,List.mem_map]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,v⟩
      have score := (rowSound _ _ cellOK.1 p hp).2.2.1
      exact ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr (score.symm.trans v)⟩,rfl⟩
    · rintro ⟨p,m,rfl⟩
      obtain ⟨hp,x⟩ := List.mem_filter.mp m
      exact ⟨⟨p,hp,rfl⟩,(rowSound _ _ cellOK.1 p hp).2.2.1.trans (beq_iff_eq.mp x)⟩
  · refine ⟨?_,(List.length_map _).trans sz⟩
    rw [← win]
    exact simple.sublist (List.filter_sublist.map _ |>.map _)

end G32Cover
