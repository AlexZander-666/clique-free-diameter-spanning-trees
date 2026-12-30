import StepsCore
namespace Steps32
open Trees32 SimpleGraph
variable {n : ℕ}

def init (U : Board n Bool) : Job (Board n ℕ) :=
  tab fun i => tab fun j =>
    ⟨if i = j then 0 else if link U i j then 1 else n+1,18⟩

def via (A : Board n ℕ) (k : V n) : Job (Board n ℕ) :=
  tab fun i => tab fun j => ⟨min (A i j) (A i k + A k j),9⟩

def floyd (U : Board n Bool) : List (V n) → Job (Board n ℕ)
  | [] => init U
  | k::ks => seqJ (floyd U ks) fun A =>
    let y := via A k
    ⟨y.val,y.ops+6⟩

def dist (U : Board n Bool) : Job (Board n ℕ) :=
  let x := floyd U (List.finRange (n+1))
  ⟨x.val,x.ops+6*(n+1)+3⟩

theorem grid_le {α : Type} (m : ℕ) (f : Fin m → Fin m → Job α) (c : ℕ)
    (h : ∀ i j, (f i j).ops ≤ c) :
    (tab fun i => tab fun j => f i j).ops ≤ 4+m*(4+m*(c+8)+8) := by
  unfold tab
  refine le_trans (loop_le _ _ (4+m*(c+8)) ?_) ?_
  · intro i
    apply le_trans (loop_le _ _ c (h i))
    simp
  simp

theorem floyd_le (U : Board n Bool) (S : List (V n)) :
    (floyd U S).ops ≤ (S.length+1)*(50*(n+1)^2) := by
  induction S with
  | nil =>
    rw [floyd]
    refine le_trans (grid_le _ _ 18 (fun _ _ => le_rfl)) ?_
    simp only [List.length_nil]
    ring_nf
    omega
  | cons k ks ih =>
    have t (A : Board n ℕ) : (via A k).ops+6 ≤ 50*(n+1)^2 := by
      refine le_trans (Nat.add_le_add_right (grid_le _ _ 9 (fun _ _ => le_rfl)) 6) ?_
      ring_nf
      omega
    rw [floyd,List.length_cons,add_mul,one_mul]
    exact seq_le _ _ ih t

theorem dist_le (U : Board n Bool) : (dist U).ops ≤ 110*(n+1)^3 := by
  have h := floyd_le U (List.finRange _)
  rw [List.length_finRange] at h
  unfold dist
  dsimp only
  ring_nf at *
  omega

def Tri (A : Board n ℕ) (v : V n) := ∀ i j, A i j ≤ A i v + A v j

theorem keep (A : Board n ℕ) (k v : V n) (h : Tri A v) : Tri (via A k).val v := by
  intro i j
  change min (A i j) (A i k + A k j) ≤
    min (A i v) (A i k + A k v) + min (A v j) (A v k + A k j)
  have a := h i j
  have b := h k j
  have c := h i k
  omega

theorem triangles (U : Board n Bool) (S : List (V n)) :
    ∀ v ∈ S, Tri (floyd U S).val v := by
  induction S with
  | nil => simp
  | cons k ks ih =>
    intro v hv
    let A := (floyd U ks).val
    rw [floyd]
    change Tri (via A k).val v
    rcases List.mem_cons.mp hv with rfl | m
    · intro i j
      change min (A i j) (A i v + A v j) ≤
        min (A i v) (A i v + A v v) + min (A v j) (A v v + A v j)
      omega
    exact keep _ _ _ (ih v m)

theorem sandwich (U : Board n Bool) (h : (graph U).Connected) (S : List (V n)) :
    ∀ i j, (graph U).dist i j ≤ (floyd U S).val i j ∧
      (floyd U S).val i j ≤ (init U).val i j := by
  induction S with
  | nil =>
    intro i j
    rw [floyd]
    refine ⟨?_,le_rfl⟩
    change _ ≤ if i = j then 0 else if link U i j then 1 else n+1
    split
    next e => simp [e]
    split
    next a => exact (dist_eq_one_iff_adj.mpr (show (graph U).Adj i j from a)).le
    obtain ⟨p,e⟩ := h.exists_walk_length_eq_dist i j
    have t := (p.isPath_of_length_eq_dist e).length_lt
    rw [Fintype.card_fin,e] at t
    exact t.le
  | cons k ks ih =>
    intro i j
    rw [floyd]
    let A := (floyd U ks).val
    change _ ≤ min (A i j) (A i k + A k j) ∧ min (A i j) (A i k + A k j) ≤ _
    exact ⟨le_min (ih i j).1 ((h.dist_triangle (v := k)).trans
      (Nat.add_le_add (ih i k).1 (ih k j).1)), (min_le_left _ _).trans (ih i j).2⟩

theorem dist_eq (U : Board n Bool) (h : (graph U).Connected) (i j : V n) :
    (dist U).val i j = (graph U).dist i j := by
  have b := sandwich U h (List.finRange (n+1))
  have t (v : V n) : Tri (dist U).val v := triangles U _ v (List.mem_finRange v)
  have upper {x y : V n} (p : (graph U).Walk x y) : (dist U).val x y ≤ p.length := by
    induction p with
    | nil =>
      rename_i x
      refine le_trans (b x x).2 ?_
      change (if x = x then 0 else _) ≤ 0
      simp
    | @cons x y z a p ih =>
      have e : (init U).val x y ≤ 1 := by
        change (if x = y then 0 else if link U x y then 1 else n+1) ≤ _
        simp [a.ne,show link U x y = true from a]
      rw [Walk.length_cons,Nat.add_comm]
      exact (t y x z).trans (Nat.add_le_add ((b x y).2.trans e) ih)
  obtain ⟨p,e⟩ := h.exists_walk_length_eq_dist i j
  exact le_antisymm ((upper p).trans_eq e) (b i j).1
end Steps32
