import LinkLex
open G32Address Count25 SimpleGraph
namespace Link32

def shift (k : ℕ) (x : Point) : Point := (k+x.1,x.2)
theorem shift_inj (k : ℕ) : Function.Injective (shift k) := by
  intro x y h
  exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h)) (show (shift k x).2 = (shift k y).2 from congrArg Prod.snd h)

theorem shift_row (k m a : ℕ) : (row m a).map (shift k) = row (k+m) a := by
  simp [row,shift,Function.comp_def]

theorem shift_pts (k m : ℕ) (L : List ℕ) :
    (tailPts m L).map (shift k) = tailPts (k+m) L := by
  induction L generalizing m with
  | nil => rfl
  | cons b L ih => rw [tailPts,List.map_append,shift_row,ih,tailPts,Nat.add_assoc]

def shiftE (k : ℕ) (e : Pair) := (shift k e.1,shift k e.2)

theorem shift_tri (k m a : ℕ) : (tri m a).map (shiftE k) = tri (k+m) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [tri,List.map_append,ih,tri,← shift_row k m a]
    simp only [List.map_map]
    rfl

theorem shift_edges (k m a : ℕ) (L : List ℕ) :
    (edges m a L).map (shiftE k) = edges (k+m) a L := by
  induction L generalizing m a with
  | nil => rfl
  | cons b L ih =>
    rw [edges,List.map_append,List.map_append,shift_tri,ih,edges,Nat.add_assoc]
    congr 2
    rw [← shift_row k m a,← shift_row k (m+1) b]
    change ((row m a).product (row (m+1) b)).map (shiftE k) = List.product _ _
    simp [List.product,shiftE,Function.comp_def,List.map_flatMap,List.flatMap_map]

theorem split_pts (k : ℕ) (L R : List ℕ) :
    tailPts k (L++R) = tailPts k L ++ tailPts (k+L.length) R := by
  induction L generalizing k with
  | nil => simp [tailPts]
  | cons b L ih =>
    rw [List.cons_append,tailPts,ih,tailPts,List.append_assoc,List.length_cons,
      show k+1+L.length = k+(L.length+1) by omega]

theorem split_edges (k a : ℕ) (L R : List ℕ) :
    edges k a (L++R) = edges k a L ++ edges (k+L.length) ((a::L).getLast (by simp)) R := by
  induction L generalizing k a with
  | nil => simp [edges]
  | cons b L ih =>
    rw [List.cons_append,edges,ih,edges,List.append_assoc,List.length_cons,
      show k+1+L.length = k+(L.length+1) by omega]
    simp only [List.append_assoc]; rfl

def Ends (L : List ℕ) := (0::L).getLast (by simp) = 0

theorem split_E (L R : List ℕ) (h : Ends L) :
    edges 0 0 (L++R) = edges 0 0 L ++ (edges 0 0 R).map (shiftE L.length) := by
  rw [split_edges,zero_add,h,shift_edges,Nat.add_zero]

theorem split_P (L R : List ℕ) :
    pts (L++R) = pts L ++ (tailPts 1 R).map (shift L.length) := by
  rw [pts,split_pts,shift_pts,Nat.add_comm 1]
  rfl

theorem end_xy (L : List ℕ) (h : Ends L) : xy L (last L) = (L.length,0) := by
  have t (k a : ℕ) (T : List ℕ) :
      (row k a ++ tailPts (k+1) T).getLast (by simp [row]) =
        (k+T.length,(a::T).getLast (by simp)) := by
    induction T generalizing k a with
    | nil => simp [tailPts,row,List.getLast_map,List.getLast_range]
    | cons b T ih =>
      refine (List.getLast_append_of_ne_nil _ (show tailPts (k+1) (b::T) ≠ [] by
        simp [tailPts,row])).trans ?_
      refine (ih (k+1) b).trans ?_
      rw [List.length_cons,show k+1+T.length = k+(T.length+1) by omega]
      rfl
  have q : (pts L).getLast (by simp [pts]) = (L.length,0) :=
    (t 0 0 L).trans (Prod.ext (Nat.zero_add _) h)
  exact (List.getLast_eq_getElem (l := pts L) (h := by simp [pts])).symm.trans q
end Link32
