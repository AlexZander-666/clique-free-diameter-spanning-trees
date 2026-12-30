import G32Shape
import Count25.Rule
import Mathlib.Data.Fintype.Fin
open Count25 G32.Cost

namespace G32Address
abbrev Point := ℕ × ℕ
abbrev Pair := Point × Point

def row (k a : ℕ) : List Point := (List.range (a+1)).map (k,·)
@[simp] theorem row_len (k a : ℕ) : (row k a).length = a+1 := by simp [row]
@[simp] theorem row_mem {k a : ℕ} {x : Point} :
    x ∈ row k a ↔ x.1 = k ∧ x.2 ≤ a := by
  rcases x with ⟨i,j⟩
  simp [row,eq_comm,and_comm]

def tailPts (k : ℕ) : List ℕ → List Point
  | [] => []
  | b::L => row k b ++ tailPts (k+1) L

def pts (L : List ℕ) := (0,0) :: tailPts 1 L
abbrev Ix (L : List ℕ) := Fin ((tailPts 1 L).length+1)
def xy (L : List ℕ) (i : Ix L) : Point := (pts L).get i
def lev (L : List ℕ) (i : Ix L) : ℕ := (xy L i).1
def last (L : List ℕ) : Ix L := Fin.last _

theorem lower (k : ℕ) (L : List ℕ) {x : Point} (h : x ∈ tailPts k L) :
    k ≤ x.1 := by
  induction L generalizing k with
  | nil => simp [tailPts] at h
  | cons b L ih =>
    rcases List.mem_append.mp h with u|u
    · exact (row_mem.mp u).1.ge
    · exact Nat.le_of_succ_le (ih _ u)

theorem tail_nodup (k : ℕ) (L : List ℕ) : (tailPts k L).Nodup := by
  induction L generalizing k with
  | nil => exact List.nodup_nil
  | cons b L ih =>
    rw [tailPts,List.nodup_append]
    exact ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range,ih _,
      fun x h y m e => (Nat.lt_irrefl k) ((lower _ _ (show x ∈ tailPts (k+1) L from e.symm ▸ m)).trans_eq (row_mem.mp h).1)⟩

theorem xy_inj (L : List ℕ) : Function.Injective (xy L) := by
  have nd : (pts L).Nodup := List.nodup_cons.mpr
    ⟨fun m => Nat.not_succ_le_zero 0 (lower _ _ m),tail_nodup _ _⟩
  exact fun {_ _} => nd.get_inj_iff.mp

theorem end_level (L : List ℕ) : lev L (last L) = L.length := by
  have go (k a : ℕ) (T : List ℕ) (h : row k a ++ tailPts (k+1) T ≠ []) :
      ((row k a ++ tailPts (k+1) T).getLast h).1 = k+T.length := by
    induction T generalizing k a with
    | nil =>
      have hm := List.getLast_mem (show row k a ≠ [] by simp [row])
      simpa [tailPts] using (row_mem.mp hm).1
    | cons b T ih =>
      rw [tailPts] at *
      refine (congrArg Prod.fst (List.getLast_append_of_ne_nil h (by simp [row]))).trans ?_
      exact (ih (k+1) b (by simp [row])).trans (by simp; omega)
  have h : pts L ≠ [] := List.cons_ne_nil _ _
  have e : ((pts L).getLast h).1 = L.length := (go 0 0 L h).trans (Nat.zero_add _)
  rw [List.getLast_eq_getElem] at e
  exact e

theorem counted (V : List Point) (i : ℕ) :
    width (fun j : Fin V.length => (V.get j).1) i =
      V.countP (fun x => decide (x.1 = i)) := by
  induction V with
  | nil => simp [width]
  | cons x V ih =>
    simp only [List.countP_cons,decide_eq_true_eq,← ih]
    unfold width
    refine (Fin.card_filter_univ_succ (n := V.length) (fun j => ((x::V).get j).1 = i)).trans ?_
    by_cases h : x.1 = i
    · rw [if_pos h, if_pos (show ((x::V).get 0).1 = i from h)]; rfl
    · rw [if_neg h, if_neg (show ¬ ((x::V).get 0).1 = i from h)]; rfl

def sizeAt (k : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b::L, i => (if i = k then b+1 else 0) + sizeAt (k+1) L i

theorem count_tail (k : ℕ) (L : List ℕ) (i : ℕ) :
    (tailPts k L).countP (fun x => decide (x.1 = i)) = sizeAt k L i := by
  induction L generalizing k with
  | nil => rfl
  | cons b L ih =>
    rw [tailPts,List.countP_append,ih,sizeAt]
    by_cases e : i = k
    · rw [if_pos e,← row_len k b]
      exact congrArg (· + _) (List.countP_eq_length.mpr fun _ h =>
        decide_eq_true ((row_mem.mp h).1.trans e.symm))
    · rw [if_neg e]
      exact congrArg (· + _) (List.countP_eq_zero.mpr fun _ h m =>
        e ((of_decide_eq_true m).symm.trans (row_mem.mp h).1))

/-- A triangular block for unordered pairs in a row, lower column first. -/
def tri (k : ℕ) : ℕ → List Pair
  | 0 => []
  | b+1 => tri k b ++ (row k b).map (·,(k,b+1))

theorem tri_spec (k b : ℕ) (x y : Point) :
    (x,y) ∈ tri k b ↔ x.1 = k ∧ y.1 = k ∧ x.2 < y.2 ∧ y.2 ≤ b := by
  induction b with
  | zero => simp [tri]; omega
  | succ b ih =>
    rcases y with ⟨i,j⟩
    rw [tri,List.mem_append,ih]
    simp only [List.mem_map,Prod.mk.injEq,row_mem]
    constructor
    · rintro (⟨u,v,w,z⟩|⟨_,⟨u,v⟩,rfl,rfl,rfl⟩)
      · exact ⟨u,v,w,by omega⟩
      · exact ⟨u,rfl,Nat.lt_succ_of_le v,le_rfl⟩
    · rintro ⟨u,rfl,w,z⟩
      by_cases e : j = b+1
      · exact Or.inr ⟨x,⟨u,by omega⟩,rfl,rfl,e.symm⟩
      · exact Or.inl ⟨u,rfl,w,by omega⟩

theorem tri_len (k b : ℕ) : 2 * (tri k b).length = b*(b+1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [tri,List.length_append,List.length_map,row_len,Nat.mul_add,ih]; ring

def edges (k a : ℕ) : List ℕ → List Pair
  | [] => []
  | b::L => (row k a ×ˢ row (k+1) b) ++ tri (k+1) b ++ edges (k+1) b L

theorem edge_len (k a : ℕ) (L : List ℕ) : 2*(edges k a L).length = twiceBand a L := by
  induction L generalizing k a with
  | nil => rfl
  | cons b L ih =>
    rw [edges,List.length_append,List.length_append,List.length_product,row_len,row_len,
      Nat.mul_add,Nat.mul_add,tri_len,ih,twiceBand]; ring

theorem edge_mem {k a : ℕ} {L : List ℕ} {x y : Point}
    (u : x ∈ row k a ++ tailPts (k+1) L) (v : y ∈ tailPts (k+1) L)
    (lt : x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) (near : y.1 ≤ x.1+1) :
    (x,y) ∈ edges k a L := by
  induction L generalizing k a with
  | nil => simp [tailPts] at v
  | cons b L ih =>
    rw [tailPts] at u v
    rw [edges,List.mem_append,List.mem_append,List.mem_product,tri_spec]
    rcases List.mem_append.mp v with t|t
    · have q := row_mem.mp t
      rcases List.mem_append.mp u with m|m
      · exact .inl (.inl ⟨m,t⟩)
      · have l := lower (k+1) (b::L) m
        exact .inl (.inr ⟨by omega,q.1,by omega,q.2⟩)
    · have l := lower _ _ t
      rcases List.mem_append.mp u with m|m
      · have := (row_mem.mp m).1; omega
      · exact .inr (ih m t)

theorem cover_edge {L : List ℕ} {i j : Ix L} (ne : i ≠ j)
    (u : lev L i ≤ lev L j + 1) (v : lev L j ≤ lev L i + 1) :
    (xy L i,xy L j) ∈ edges 0 0 L ∨ (xy L j,xy L i) ∈ edges 0 0 L := by
  have one (s t : Ix L) (lt : lev L s < lev L t ∨
      (lev L s = lev L t ∧ (xy L s).2 < (xy L t).2)) (h : lev L t ≤ lev L s + 1) :
      (xy L s,xy L t) ∈ edges 0 0 L := by
    refine edge_mem ((pts L).get_mem s) ?_ lt h
    rcases List.mem_cons.mp (show xy L t ∈ pts L from (pts L).get_mem t) with e|e
    · unfold lev at lt
      rw [e] at lt
      simp at lt
    · exact e
  by_cases h : lev L i < lev L j ∨ (lev L i = lev L j ∧ (xy L i).2 < (xy L j).2)
  · exact .inl (one _ _ h v)
  · apply Or.inr
    apply one _ _ _ u
    have z : ¬ (lev L i = lev L j ∧ (xy L i).2 = (xy L j).2) :=
      fun e => ne (xy_inj _ (Prod.ext e.1 e.2))
    omega
end G32Address
