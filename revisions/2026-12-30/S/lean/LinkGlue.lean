import LinkSplit
open G32Address Count25 SimpleGraph
namespace Link32
abbrev size (L : List ℕ) := (tailPts 1 L).length
theorem sizes (L R : List ℕ) : size (L++R) = size L+size R := by
  simp only [size,point_count,List.sum_append,List.length_append]; omega

structure Boundary (L R : List ℕ) where
  g : Glue (Ix L) (Ix R) (Ix (L++R))
  a : g.a = last L
  b : g.b = 0
  root : g.i 0 = 0
  tip : g.j (last R) = last (L++R)
  left : ∀ i, xy (L++R) (g.i i) = xy L i
  right : ∀ j, xy (L++R) (g.j j) = shift L.length (xy R j)

def boundary (L R : List ℕ) (h : Ends L) : Boundary L R := by
  have s := sizes L R
  let i : Ix L ↪ Ix (L++R) :=
    ⟨fun x => ⟨x.val,Nat.lt_of_lt_of_le x.isLt (Nat.succ_le_succ ((Nat.le_add_right _ _).trans s.ge))⟩,
      fun _ _ e => Fin.ext (congrArg (@Fin.val (size (L++R)+1)) e)⟩
  let j : Ix R ↪ Ix (L++R) :=
    ⟨fun x => ⟨size L+x.val,by
      have t : x.val ≤ size R := Nat.le_of_lt_succ x.isLt
      change _ < size (L++R)+1
      omega⟩,fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  let p : Ix (L++R) → Ix L := fun x => ⟨min x.val (size L),Nat.lt_succ_of_le (min_le_right ..)⟩
  let q : Ix (L++R) → Ix R := fun x => ⟨x.val-size L,by
    have u : x.val ≤ size (L++R) := Nat.le_of_lt_succ x.isLt
    change _ < size R+1
    omega⟩
  have meet : i (last L) = j 0 := rfl
  have cover (x : Ix (L++R)) : (∃ u, i u = x) ∨ ∃ v, j v = x := by
    rcases le_total x.val (size L) with a|a
    · exact .inl ⟨p x,Fin.ext (min_eq_left a)⟩
    · exact .inr ⟨q x,Fin.ext (Nat.add_sub_of_le a)⟩
  let g : Glue (Ix L) (Ix R) (Ix (L++R)) :=
    ⟨i,j,last L,0,meet,cover,p,q,
      fun x => Fin.ext (min_eq_left (Nat.le_of_lt_succ x.isLt)),
      fun x => Fin.ext (min_eq_right (Nat.le_add_right ..)),
      fun x => Fin.ext (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ x.isLt)),
      fun x => Fin.ext (Nat.add_sub_cancel_left ..)⟩
  have left (x) : xy (L++R) (i x) = xy L x := by
    change (pts (L++R))[x.val]'(i x).isLt = _
    simp only [split_P]
    exact List.getElem_append_left (show x.val < (pts L).length from x.isLt)
  refine ⟨g,rfl,rfl,rfl,Fin.ext s.symm,left,?_⟩
  intro y
  refine Fin.cases ?_ (fun z => ?_) y
  · exact (left (last L)).trans (end_xy L h)
  · change (pts (L++R))[size L+(z.val+1)]'(j z.succ).isLt =
      shift L.length ((tailPts 1 R)[z.val])
    simp only [split_P]
    rw [List.getElem_append_right (by change size L+1 ≤ _; omega)]
    rw [List.getElem_map]
    congr 2
    change size L + (z.val+1) - (size L + 1) = _
    omega
end Link32
