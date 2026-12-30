import Cofactor
open Count25 Count25.TreeDP SimpleGraph Matrix
namespace Trees32
variable {n : ℕ}

theorem rowZero (es : List (V n × V n)) (i : V n) : (∑ j, lap id es i j) = 0 := by
  induction es with
  | nil => simp [lap]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [lap,Matrix.add_apply,Finset.sum_add_distrib,ih,add_zero,link,square,
      of_apply,Pi.sub_apply,id_eq,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp [unitAt]

theorem offLink (u v i j : V n) (h : i ≠ j) :
    link u v i j = if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -1 else 0 := by
  simp only [link,square,of_apply,Pi.sub_apply,unitAt]
  split_ifs <;> grind

open scoped Classical in
theorem off (es : List (V n × V n)) (hf : fresh es = true)
    (i j : V n) (h : i ≠ j) :
    lap id es i j = if (graph es).Adj i j then -1 else 0 := by
  classical
  induction es with
  | nil => simp [lap,graph]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    obtain ⟨miss,fr⟩ := Bool.and_eq_true_iff.mp hf
    have absent := missing_sound u v es miss
    rw [lap,Matrix.add_apply,offLink _ _ i j h,ih fr]
    simp only [graph,sup_adj,edge_adj,id_eq]
    by_cases a : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have z : ¬ (graph es).Adj i j := by
        rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact absent
        · exact fun e => absent e.symm
      simp [a,z,h]
    · simp [a]

def standard (G : SimpleGraph (V n)) [DecidableRel G.Adj] : Mat n :=
  Matrix.of fun i j => if i = j then (G.degree i : ℤ) else if G.Adj i j then -1 else 0

theorem standardRows (G : SimpleGraph (V n)) [DecidableRel G.Adj] (i : V n) :
    (∑ j, standard G i j) = 0 := by
  have e (j : V n) : standard G i j =
      (if i = j then (G.degree i : ℤ) else 0) - (if G.Adj i j then 1 else 0) := by
    by_cases h : i = j
    · subst j
      simp [standard]
    · simp only [standard,of_apply,if_neg h]
      split <;> simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_boole]
  simp [degree,neighborFinset_eq_filter]

theorem lap_eq (es : List (V n × V n)) (hf : fresh es = true)
    [DecidableRel (graph es).Adj] : lap id es = standard (graph es) := by
  ext i j
  have e (k : V n) (h : i ≠ k) : lap id es i k = standard (graph es) i k := by
    rw [off es hf i k h,standard,of_apply,if_neg h]
    split_ifs <;> rfl
  by_cases h : i = j
  · subst j
    have s := (rowZero es i).trans (standardRows (graph es) i).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => standard (graph es) i j) (Finset.mem_univ i)] at s
    have v : (∑ j ∈ Finset.univ.erase i, lap id es i j) =
        ∑ j ∈ Finset.univ.erase i, standard (graph es) i j :=
      Finset.sum_congr rfl fun j hj => e j (Finset.mem_erase.mp hj).1.symm
    rw [v] at s
    exact add_right_cancel s
  · exact e j h

theorem freshSorted (es : List (V n × V n)) (nd : es.Nodup)
    (sorted : ∀ e ∈ es, e.1 < e.2) : fresh es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [fresh,Bool.and_eq_true_iff]
    refine ⟨?_,ih nd (fun f hf => sorted f (by simp [hf]))⟩
    have h := sorted e (by simp)
    have aux (L : List (V n × V n)) (hn : e ∉ L) (hl : ∀ f ∈ L, f.1 < f.2) :
        missing e.1 e.2 L = true := by
      induction L with
      | nil => rfl
      | cons f L rec =>
        rw [missing,Bool.and_eq_true_iff,decide_eq_true_eq]
        refine ⟨?_,rec (fun x => hn (List.mem_cons_of_mem f x))
          (fun k hk => hl k (List.mem_cons_of_mem f hk))⟩
        rintro (⟨x,y⟩|⟨x,y⟩)
        · exact hn (List.mem_cons.mpr (.inl (Prod.ext x y)))
        · have m := hl f (by simp)
          rw [x,y] at h
          exact (not_lt_of_ge (le_of_lt m)) h
    exact aux es ne (fun f hf => sorted f (List.mem_cons_of_mem e hf))

theorem graphAdj (es : List (V n × V n)) (i j : V n) :
    (graph es).Adj i j ↔ ((i,j) ∈ es ∨ (j,i) ∈ es) ∧ i ≠ j := by
  induction es with
  | nil => simp [graph]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [graph,sup_adj,edge_adj,ih,List.mem_cons,Prod.mk.injEq]
    tauto

noncomputable def edges (G : SimpleGraph (V n)) [DecidableRel G.Adj] :=
  (Finset.univ.filter fun p : V n × V n => p.1 < p.2 ∧ G.Adj p.1 p.2).toList

theorem encode (G : SimpleGraph (V n)) [DecidableRel G.Adj] :
    fresh (edges G) = true ∧ graph (edges G) = G := by
  constructor
  · apply freshSorted _ (Finset.nodup_toList _)
    intro e he
    simp only [Finset.mem_toList,Finset.mem_filter] at he
    exact he.2.1
  · ext i j
    rw [graphAdj]
    simp only [edges,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨(⟨_,h⟩|⟨_,h⟩),_⟩
      · exact h
      · exact h.symm
    · intro h
      exact ⟨(lt_or_gt_of_ne h.ne).imp (fun l => ⟨l,h⟩) (fun l => ⟨l,h.symm⟩),h.ne⟩

theorem allGraphs (G : SimpleGraph (V n)) [DecidableRel G.Adj] (r : V n) :
    minor (standard G) r = (tau G : ℤ) := by
  obtain ⟨fr,e⟩ := encode G
  generalize edges G = es at fr e
  subst G
  rw [← lap_eq es fr, matrixTree r es fr]
end Trees32
