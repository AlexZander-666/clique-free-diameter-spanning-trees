import StepsCore
namespace Steps32
open Trees32 Finset G32.Cost
variable {n w : ℕ}

def across (A : List ℕ) (i j : ℕ) : ℕ :=
  let l := fun k => (seek A k).val
  if i < j ∧ l i ≤ l j+1 ∧ l j ≤ l i+1 then 1 else 0

def area (A : List ℕ) (m : ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, across A i j

theorem triangle (a : ℕ) :
    2*(∑ i ∈ range (a+1), ∑ j ∈ range (a+1), if i < j then 1 else 0 : ℕ) = a*(a+1) := by
  have t : (∑ i ∈ range (a+1), ∑ j ∈ range (a+1), if i < j then 1 else 0 : ℕ) =
      (a+1).choose 2 := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    change (∑ i : Fin (a+1), ∑ j : Fin (a+1), if i < j then 1 else 0 : ℕ) = _
    rw [← Fintype.sum_prod_type (fun e : Fin (a+1) × Fin (a+1) => if e.1 < e.2 then (1:ℕ) else 0)]
    simp [sum_boole,Fintype.card_product_filter_lt]
  rw [t,Nat.choose_two_right,Nat.add_sub_cancel]
  have e : 2 ∣ (a+1)*a := by
    rcases Nat.even_or_odd a with ⟨k,e⟩|⟨k,e⟩
    · exact ⟨(a+1)*k,by rw [e]; ring⟩
    · exact ⟨(k+1)*a,by rw [e]; ring⟩
  rw [Nat.mul_div_cancel' e,Nat.mul_comm]

theorem head_area (a : ℕ) (L : List ℕ) :
    2 * area (a::L) (a+1) = a*(a+1) := by
  have z (i : ℕ) (hi : i ∈ range (a+1)) : (seek (a::L) i).val = 0 := by
    rw [seek,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine Eq.trans (congrArg (2*·) ?_) (triangle a)
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp [across,z i hi,z j hj]

theorem area_add (a b : ℕ) (T : List ℕ) (m : ℕ) (h : b+1 ≤ m) :
    area (a::b::T) (a+1+m) =
      area (a::b::T) (a+1) + (a+1)*(b+1) + area (b::T) m := by
  let A := a::b::T
  have shift (i : ℕ) : (seek A (a+1+i)).val = (seek (b::T) i).val+1 := by
    unfold A
    rw [seek,if_neg (by omega),Nat.add_sub_cancel_left]
  have rt (i j : ℕ) : across A (a+1+i) (a+1+j) = across (b::T) i j := by
    simp [across,shift]
  have lt (i : ℕ) (hi : i ∈ range (a+1)) (j : ℕ) : across A (a+1+j) i = 0 := by
    have t := mem_range.mp hi
    simp [across,show ¬ a+1+j < i by omega]
  have cc (i : ℕ) (hi : i ∈ range (a+1)) :
      (∑ j ∈ range m, across A i (a+1+j)) = b+1 := by
    have t := mem_range.mp hi
    have u : (seek A i).val = 0 := by unfold A; rw [seek,if_pos (by omega)]
    have one (j : ℕ) : across A i (a+1+j) = if j < b+1 then 1 else 0 := by
      unfold across
      dsimp only
      have e : (seek (b::T) j).val = 0 ↔ j ≤ b := by rw [seek]; split <;> rename_i hh <;> simp [hh]
      simp only [u,shift]
      split_ifs <;> omega
    simp_rw [one]
    have e : (range m).filter (fun i => i < b+1) = range (b+1) := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,e,card_range,Nat.cast_id]
  unfold area
  rw [sum_range_add]
  congr 1
  · have t (i : ℕ) (hi : i ∈ range (a+1)) :
        (∑ j ∈ range (a+1+m), across A i j) =
        (∑ j ∈ range (a+1), across A i j) + (b+1) := by
      rw [sum_range_add,cc i hi]
    rw [sum_congr rfl t,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  · apply sum_congr rfl
    intro i _
    rw [sum_range_add,sum_eq_zero (fun j hj => lt j hj i),zero_add]
    exact sum_congr rfl (fun j _ => rt i j)

theorem band_area (L : List ℕ) (a : ℕ) :
    2 * area (a::L) (a+L.sum+L.length+1) = a*(a+1) + twiceBand a L := by
  induction L generalizing a with
  | nil => simpa [twiceBand] using head_area a []
  | cons b T ih =>
    rw [List.sum_cons,List.length_cons,
      show a+(b+T.sum)+(T.length+1)+1 = a+1+(b+T.sum+T.length+1) by omega,
      area_add a b T _ (by omega),mul_add,mul_add,head_area,ih,twiceBand]
    ring

theorem slots (L : List ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1) :
    (∑ i, (widths (levels (w+L.length) L).val).val i) ≤ edgeCap w := by
  have eq : (∑ i, (widths (levels (w+L.length) L).val).val i) =
      area (0::L) (w+L.length+1) := by
    unfold area
    simp_rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [widths,tab,addUp,loop,id_eq]
    apply sum_congr rfl
    intro j _
    simp only [bandCell,decide_eq_true_eq,across]
    rfl
  have t := band_area L 0
  simp only [zero_add,hw,zero_mul] at t
  rw [eq]
  have u := band L w hw h
  omega

def before (z : V n → ℕ) (i : V n) := ∑ k, if k < i then z k else 0

theorem block_le (z : V n → ℕ) (i : V n) : before z i + z i ≤ ∑ k, z k := by
  have e : z i = ∑ k, if k = i then z k else 0 := by simp
  unfold before
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases t : k = i
  · subst k; simp
  simp [t]; split <;> omega

theorem block_next (z : V n → ℕ) {i j : V n} (h : i < j) :
    before z i + z i ≤ before z j := by
  have e : z i = ∑ k, if k = i then z k else 0 := by simp
  unfold before
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases t : k = i
  · subst k; simp [h]
  by_cases b : k < i
  · simp [b,t,b.trans h]
  simp [b,t]

def indicator (l : V n → ℕ) (i j : V n) : ℕ := if bandCell l i j then 1 else 0
def pos (l : V n → ℕ) (i j : V n) :=
  before (widths l).val i + before (indicator l i) j

theorem within (l : V n → ℕ) {i j : V n} (h : bandCell l i j) :
    before (indicator l i) j < (widths l).val i := by
  have t := block_le (indicator l i) j
  rw [show indicator l i j = 1 by simp [indicator,h]] at t
  exact t

theorem ordered (l : V n → ℕ) {i j u v : V n}
    (h : bandCell l i j) (e : i < u ∨ i = u ∧ j < v) : pos l i j < pos l u v := by
  unfold pos
  rcases e with a|⟨rfl,b⟩
  · have x := block_next (widths l).val a
    have y := within l h
    omega
  · have x := block_next (indicator l i) b
    rw [show indicator l i j = 1 by simp [indicator,h]] at x
    omega

theorem safeIndex (L : List ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1)
    {i j : V (w+L.length)} (b : bandCell (levels (w+L.length) L).val i j) :
    pos (levels (w+L.length) L).val i j < edgeCap w :=
  lt_of_lt_of_le (Nat.add_lt_add_left (within _ b) _)
    ((block_le _ i).trans (slots L hw h))

theorem cell_eq (l : V n → ℕ) (bits : Bits w) {i j : V n} (h : bandCell l i j)
    (hp : pos l i j < edgeCap w) :
    (graph (upper l bits).val).Adj i j ↔ bits ⟨pos l i j,hp⟩ = 1 := by
  have a := (of_decide_eq_true h).1
  have f : (upper l bits).val j i = false := by
    change (bandCell l j i && _) = false
    simp [bandCell,not_lt.mpr a.le]
  have e : (upper l bits).val i j =
      (bandCell l i j && (if h : pos l i j < edgeCap w then bits ⟨pos l i j,h⟩ == 1 else false)) := by
    have eq : (∑ k, if k < j ∧ bandCell l i k then (1:ℕ) else 0) =
        before (indicator l i) j := by
      apply sum_congr rfl
      intro k _
      simp [indicator,ite_and]
    unfold upper seqJ tab cell addUp loop
    dsimp only [id_eq]
    simp only [eq]
    rfl
  change link _ _ _ = true ↔ _
  simp [link,e,f,h,hp,a.ne]
end Steps32
