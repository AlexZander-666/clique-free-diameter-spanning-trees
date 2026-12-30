import StepsRows
namespace Steps32
open Trees32 SimpleGraph Count25
variable {n : ℕ}

theorem seek_max (L : List ℕ) (a i : ℕ) (h : i ≤ a+L.sum+L.length) :
    (seek (a::L) i).val ≤ L.length ∧
    (i = a+L.sum+L.length → (seek (a::L) i).val = L.length) := by
  induction L generalizing a i with
  | nil => simp only [List.sum_nil,List.length_nil,add_zero] at h; simp [seek,h]
  | cons b l ih =>
    simp only [List.sum_cons,List.length_cons] at *
    rw [seek]
    split
    · dsimp only; omega
    · dsimp only
      specialize ih b (i-(a+1)) (by omega)
      omega

def UniqueAt (a : ℕ) (L : List ℕ) (k : ℕ) :=
  ∀ i j, i ≤ a+L.sum+L.length → j ≤ a+L.sum+L.length →
    (seek (a::L) i).val = k → (seek (a::L) j).val = k → i = j

theorem uniq_zero (L : List ℕ) : UniqueAt 0 L 0 := by
  intro i j _ _ e f
  rw [seek] at e f
  split at e <;> split at f <;> dsimp only at e f <;> omega

theorem uniq_step (a b k : ℕ) (L : List ℕ) (h : UniqueAt b L k) :
    UniqueAt a (b::L) (k+1) := by
  intro i j hi hj e f
  simp only [List.sum_cons,List.length_cons] at hi hj
  rw [seek] at e f
  split at e <;> split at f <;> dsimp only at e f <;> try omega
  have t := h (i-(a+1)) (j-(a+1)) (by omega) (by omega) (by omega) (by omega)
  omega

theorem marked (L : List ℕ) (a j k : ℕ) (h : k ∈ (markScan L a j).val) :
    j ≤ k ∧ k < j+L.length ∧ UniqueAt a L (k-j) ∧ UniqueAt a L (k-j+1) := by
  induction L generalizing a j with
  | nil => simp [markScan] at h
  | cons b l ih =>
    have step (g : k ∈ (markScan l b (j+1)).val) :
        j ≤ k ∧ k < j+(b::l).length ∧ UniqueAt a (b::l) (k-j) ∧
        UniqueAt a (b::l) (k-j+1) := by
      obtain ⟨x,y,u,v⟩ := ih b (j+1) g
      rw [show k-j = k-(j+1)+1 by omega,List.length_cons]
      exact ⟨by omega,by omega,uniq_step _ _ _ _ u,uniq_step _ _ _ _ v⟩
    rw [markScan] at h
    dsimp only at h
    split at h
    next e =>
      rcases List.mem_cons.mp h with rfl|t
      · obtain ⟨rfl,rfl⟩ := e
        rw [Nat.sub_self,List.length_cons]
        exact ⟨le_rfl,by omega,uniq_zero _,uniq_step _ _ _ _ (uniq_zero _)⟩
      exact step t
    exact step h

theorem first_min (L : List ℕ) (a j : ℕ) (x : ℕ) (T : List ℕ)
    (h : (markScan L a j).val = x::T) : ∀ y ∈ T, x < y := by
  induction L generalizing a j with
  | nil => simp [markScan] at h
  | cons b l ih =>
    rw [markScan] at h
    dsimp only at h
    split at h
    · obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact fun y hy => (marked _ _ _ _ hy).1
    exact ih b (j+1) h

structure Regular (l : V n → ℕ) (D : ℕ) (M : List ℕ) : Prop where
  bounded : ∀ i, l i ≤ D
  last : ∃ z, l z = D
  cuts : ∀ a ∈ M, a < D ∧
    (∀ i j, l i = a → l j = a → i = j) ∧
    (∀ i j, l i = a+1 → l j = a+1 → i = j)
  first : ∀ a T, M = a::T → ∀ b ∈ T, a < b

theorem regular (L : List ℕ) (h : n = L.sum+L.length) :
    Regular (levels n L).val L.length (markScan L 0 0).val := by
  have cap (i : V n) : i.val ≤ 0+L.sum+L.length := by omega
  have atK (k : ℕ) (u : UniqueAt 0 L k) (i j : V n)
      (e : (levels n L).val i = k) (f : (levels n L).val j = k) : i = j :=
    Fin.ext (u _ _ (cap i) (cap j) e f)
  refine ⟨fun i => (seek_max L 0 _ (cap i)).1,⟨Fin.last n,?_⟩,?_,first_min L 0 0⟩
  · exact (seek_max L 0 _ (cap (Fin.last n))).2 (by simp [h])
  intro a ha
  obtain ⟨_,b,u,v⟩ := marked _ _ _ _ ha
  simp only [zero_add,Nat.sub_zero] at b u v
  exact ⟨b,atK _ u,atK _ v⟩

/-- Extensional array copy of the ordered mark list. -/
def marks (M : List ℕ) := fun i : Fin M.length => M.get i

def packed (M : List ℕ) : Fin M.length → ℕ :=
  let a := M.toArray
  fun i => a[i.val]'(by simp [a])

@[csimp] theorem marks_packed : marks = packed := by
  funext M i
  simp [marks,packed]

theorem crossing {G : SimpleGraph (V n)} {l : V n → ℕ} (g : Layered G 0 l)
    (a : ℕ) (unique : ∀ i j, l i = a → l j = a → i = j)
    (x z : V n) (hx : l x ≤ a) (hz : a < l z) (h : G.dist x z ≤ l z) :
    ∀ y, a < l y → G.dist x y ≤ l y := by
  have ascend {y : V n} (p : G.Walk y z) (hy : l y ≤ a) :
      ∃ b, l b = a ∧ G.dist y b + l z ≤ p.length + a := by
    induction p with
    | nil => omega
    | @cons u v t e p ih =>
      by_cases eq : l u = a
      · refine ⟨u,eq,?_⟩
        simpa [eq,Nat.add_comm] using walk_band g.band (Walk.cons e p)
      have le := g.band e
      obtain ⟨b,eb,w⟩ := ih hz h (by omega)
      have s := g.connected.dist_triangle (u := u) (v := v) (w := b)
      rw [dist_eq_one_iff_adj.mpr e] at s
      exact ⟨b,eb,by rw [Walk.length_cons]; omega⟩
  obtain ⟨p,ep⟩ := g.connected.exists_walk_length_eq_dist x z
  obtain ⟨b,eb,w⟩ := ascend p hx
  have base : G.dist x b ≤ a := by omega
  suffices ∀ y, a ≤ l y → G.dist x y ≤ l y from fun y hy => this y hy.le
  intro y hy
  induction y using WellFounded.induction (measure l).wf with
  | h y ih =>
    by_cases eq : l y = a
    · rw [unique y b eq eb,eb]; exact base
    obtain ⟨u,e,eu⟩ := g.prev y (by omega)
    have t := ih u (show l u < l y by omega) (by omega)
    have s := g.connected.dist_triangle (u := x) (v := u) (w := y)
    rw [dist_eq_one_iff_adj.mpr e] at s
    omega
end Steps32
