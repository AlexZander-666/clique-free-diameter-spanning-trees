import G32Band
open Count25 Count25.Classify Count25.Layout SimpleGraph
namespace G32Address
noncomputable section

def collect (f : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (f k - 1) :: collect f (k+1) n

@[simp] theorem collect_length (f : ℕ → ℕ) (k n : ℕ) :
    (collect f k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [collect,ih]

theorem collect_get (f : ℕ → ℕ) (k n i : ℕ) (hi : i < n) :
    (collect f k n)[i]? = some (f (k+i)-1) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [collect,List.getElem?_cons_succ,ih _ _ (by omega)]
      rw [show k+1+i = k+i.succ by omega]

theorem collect_sum (f : ℕ → ℕ) (k n : ℕ) :
    (collect f k n).sum = ∑ i ∈ Finset.range n, (f (k+i)-1) := by
  induction n generalizing k with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,List.sum_cons,ih,Finset.sum_range_succ',Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k+1+i = k+(i+1) by omega]

theorem collect_size (f : ℕ → ℕ) (k n i : ℕ)
    (p : ∀ j, k ≤ j → j < k+n → 0 < f j) :
    sizeAt k (collect f k n) i = if k ≤ i ∧ i < k+n then f i else 0 := by
  induction n generalizing k with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [collect,sizeAt,ih (k+1) (fun j a b => p j (by omega) (by omega))]
    have := p k le_rfl (by omega)
    split_ifs <;> first | omega | subst i; omega

variable {P : Net} [Fintype P.V]
def widths (P : Net) [Fintype P.V] := collect (num P) 1 P.ht

@[simp] theorem widths_len (P : Net) [Fintype P.V] :
    (widths P).length = P.ht := collect_length ..

theorem widths_sum (h : P.Rooted) : (widths P).sum = P.cost := by
  unfold widths
  rw [collect_sum,← P.width_total h,Finset.sum_range_succ']
  change _ = (∑ i ∈ Finset.range P.ht, (num P (i+1) - 1)) + (num P 0 - 1)
  rw [root_num,Nat.sub_self,Nat.add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]

theorem widths_valid (h : P.Atom) (pos : 0 < P.cost) {b : Bool} {R : Runs}
    (finish : P.Closed ∨ b = false ∧ R = []) : Valid (widths P) b R := by
  refine ⟨by rw [widths_sum h.1]; exact pos, ?_, ?_⟩
  · intro i e
    have lt : i < (widths P).length := by
      by_contra! a
      rw [List.getElem?_eq_none a] at e; contradiction
    rw [widths_len] at lt ⊢
    rw [widths,collect_get _ _ _ _ lt,Option.some.injEq] at e
    by_contra m
    have u : 2 ≤ num P (1+i) := P.thick h.2.2 _ (by omega) (by omega)
    omega
  · rcases finish with c|c
    · have z : num P P.ht = 1 := (P.single_iff _).mp ⟨P.z,rfl,c⟩
      have l := h.2.1
      left
      rw [widths_len,widths,collect_get _ _ _ _ (by omega),show 1+(P.ht-1) = P.ht by omega,z]
    · exact .inr c

theorem widths_match (h : P.Rooted) (i : ℕ) :
    width (lev (widths P)) i = num P i := by
  refine (counted (pts (widths P)) i).trans ?_
  simp only [pts,List.countP_cons,count_tail,decide_eq_true_eq,widths]
  rw [collect_size (num P) 1 P.ht i (fun j _ a =>
    width_pos (d := P.ht) P.conn (rfl : P.G.dist P.o P.z = P.ht) j (Finset.mem_range.mpr (by omega)))]
  by_cases hi : i = 0
  · subst i; simp [root_num]
  · rw [if_neg (Ne.symm hi),Nat.add_zero]
    split
    · rfl
    · exact (above h (i := i) (by omega)).symm

theorem align (h : P.Rooted) :
    ∃ e : Ix (widths P) ≃ P.V, e 0 = P.o ∧ e (last (widths P)) = P.z ∧
      ∀ i, P.G.dist P.o (e i) = lev (widths P) i := by
  classical
  obtain ⟨_,_,f,eq⟩ := level_match (P := P) (l := lev (widths P)) rfl rfl (widths_match h)
  let z := last (widths P)
  let j := f.symm P.z
  have a : lev (widths P) z = P.ht := (end_level _).trans (widths_len P)
  have b : lev (widths P) j = P.ht := (eq j).symm.trans
    (congrArg (P.G.dist P.o) (f.apply_symm_apply P.z))
  let e := (Equiv.swap z j).trans f
  have l (i) : P.G.dist P.o (e i) = lev (widths P) i := by
    refine (eq _).trans ?_
    by_cases x : i = z
    · subst i; rw [Equiv.swap_apply_left,b,a]
    by_cases y : i = j
    · subst i; rw [Equiv.swap_apply_right,a,b]
    rw [Equiv.swap_apply_of_ne_of_ne x y]
  refine ⟨e,(P.conn.dist_eq_zero_iff.mp (l 0)).symm,?_,l⟩
  change f (Equiv.swap z j z) = P.z
  rw [Equiv.swap_apply_left]
  exact f.apply_symm_apply _
end
end G32Address
