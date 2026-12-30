import StepsMarks
import Cut
namespace Steps32
open Trees32 SimpleGraph Count25
variable {n D d p : ℕ} {G : SimpleGraph (V n)} {l : V n → ℕ} {M : List ℕ}

/-- The coefficient of a marked column is one exactly when both endpoints
    remain reachable after deleting that actual edge. -/
theorem cut_ok (g : Layered G 0 l) (q : Regular l D M) (k : Fin M.length) :
    ∃ u v, G.Adj u v ∧ l u = marks M k ∧ l v = marks M k+1 ∧
      ∀ x y, (G.deleteEdges {s(u,v)}).Reachable x y ↔
        same (l x) (l y) (marks M k) = true := by
  let a := marks M k
  obtain ⟨b,low,high⟩ := q.cuts a (List.get_mem M k)
  obtain ⟨z,hz⟩ := q.last
  obtain ⟨v,hv⟩ := level_exists g.connected ((g.dist z).trans hz) (a+1) b
  rw [g.dist] at hv
  obtain ⟨u,e,hu⟩ := g.prev v (by omega)
  have eq : l u = a := by omega
  let f := fun i => decide (l i ≤ a)
  have ne : f u ≠ f v := by simp [f,eq,hv]
  have onlyEdge (x y : V n) (t : G.Adj x y) (c : f x ≠ f y) : s(x,y) = s(u,v) := by
    have t1 := g.band t
    have t2 := g.band t.symm
    by_cases r : l x ≤ a
    · have s : ¬l y ≤ a := fun s => c (by simp [f,r,s])
      rw [low x u (by omega) eq,high y v (by omega) hv]
    · have s : l y ≤ a := by by_contra s; exact c (by simp [f,r,s])
      rw [low y u (by omega) eq,high x v (by omega) hv,Sym2.eq_swap]
  refine ⟨u,v,e,eq,hv,fun x y => ?_⟩
  rw [Bridge.splitCut g.connected f u v ne onlyEdge]
  simp [same,f,a]

theorem sum_trial (p t : ℕ) (h : 0 < p) : (∑ k, (trial p t).val k) = t := by
  let i : Fin p := ⟨0,h⟩
  have e (k : Fin p) : (trial p t).val k = if k = i then t else 0 := by
    change (if k.val = 0 then t else 0) = _
    simp [i,Fin.ext_iff]
  simp [e]

theorem trial_ok (g : Layered G 0 l) (q : Regular l D M) :
    (∃ x, Family D d l (marks M) G x) ↔
    Family D d l (marks M) G (trial M.length (d-D)).val := by
  refine ⟨?_,fun a => ⟨_,a⟩⟩
  rintro ⟨x,h,t,r⟩
  cases M with
  | nil =>
    have e : (trial [].length (d-D)).val = x := by funext i; exact Fin.elim0 i
    rw [e]
    exact ⟨h,t,r⟩
  | cons a T =>
    let m := marks (a::T)
    let y := (trial (a::T).length (d-D)).val
    obtain ⟨z,hz⟩ := q.last
    obtain ⟨b,unique,_⟩ := q.cuts a (by simp)
    have cross (i j : V n) (hi : l i ≤ a) (hj : a < l j) : G.dist i j ≤ D := by
      have zero : contribution l m x i z = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk : m k ∈ a::T := List.get_mem _ _
        have k1 : a ≤ m k := by
          rcases List.mem_cons.mp hk with e|e
          · exact e.ge
          exact (q.first a T rfl _ e).le
        have k2 := (q.cuts _ hk).1
        simp [same,hi.trans k1,hz,not_le.mpr k2]
      have u := r i z
      change G.dist i z ≤ D + contribution l m x i z at u
      rw [zero,add_zero] at u
      exact (crossing g a unique i z hi (by omega) (by omega) j hj).trans (q.bounded j)
    refine ⟨h,sum_trial _ _ (by simp),?_⟩
    intro i j
    change G.dist i j ≤ D + contribution l m y i j
    by_cases e : l i ≤ a ↔ l j ≤ a
    · have eq : contribution l m y i j = d-D := by
        refine Eq.trans ?_ (sum_trial (a::T).length (d-D) (by simp))
        apply Finset.sum_congr rfl
        intro k _
        change (if same (l i) (l j) (m k) then y k else 0) = y k
        by_cases z : k.val = 0
        · have k0 : k = ⟨0,by simp⟩ := Fin.ext z
          rw [k0]
          change (if same (l i) (l j) a then _ else _) = _
          simp [same,e]
        · have e0 : y k = 0 := if_neg z
          simp [e0]
      have le : contribution l m x i j ≤ ∑ k, x k := by
        apply Finset.sum_le_sum
        intro k _
        split <;> omega
      rw [eq,← t]
      exact (r i j).trans (Nat.add_le_add_left le _)
    · apply le_trans _ (Nat.le_add_right _ _)
      by_cases hi : l i ≤ a
      · exact cross i j hi (by omega)
      rw [dist_comm]
      exact cross j i (by omega) (by omega)
end Steps32
