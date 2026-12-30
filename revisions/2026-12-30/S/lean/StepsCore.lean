import Eliminate

/- A strict, finite-table unit RAM. A Job carries its denotation and the work of
   its schedule. Tables are filled once and thereafter addressed in one read.
   Cost annotations apply to scalar basic blocks, never to graph oracles. -/
namespace Steps32
open Trees32 SimpleGraph
structure Job (α : Type) where
  val : α
  ops : ℕ

variable {α β I : Type} {n w : ℕ}

def seqJ (a : Job α) (f : α → Job β) : Job β :=
  let b := f a.val
  ⟨b.val, a.ops + b.ops⟩

/-- Indexed fill or reduction, including index increment, test, read/write,
    accumulator update and control. Empty domains have a setup cost. -/
def loop [Fintype I] (f : I → Job α) (finish : (I → α) → β) : Job β :=
  ⟨finish (fun i => (f i).val), 4 + ∑ i, ((f i).ops + 8)⟩

def tab (f : Fin n → Job α) : Job (Fin n → α) := loop f id

/-- Use the eager array schedule also when evaluating local examples.
    This equality covers costs and values, without adding an axiom. -/
def cached (f : Fin n → Job α) : Job (Fin n → α) :=
  let a := Vector.ofFn f
  ⟨fun i => a[i.val].val, 4 + ∑ i : Fin n, (a[i.val].ops + 8)⟩

@[csimp] theorem tab_cached : @tab = @cached := by
  funext α n f
  simp [tab,cached,loop]

def addUp [Fintype I] (f : I → Job ℕ) : Job ℕ := loop f (fun t => ∑ i, t i)
def every [Fintype I] (f : I → Job Bool) : Job Bool :=
  loop f (fun t => decide (∀ i, t i = true))

theorem every_iff [Fintype I] (f : I → Job Bool) :
    (every f).val = true ↔ ∀ i, (f i).val = true := by simp [every,loop]

theorem loop_le [Fintype I] (f : I → Job α) (g : (I → α) → β)
    (c : ℕ) (h : ∀ i, (f i).ops ≤ c) :
    (loop f g).ops ≤ 4 + Fintype.card I * (c+8) := by
  apply Nat.add_le_add_left
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.add_le_add_right (h i) 8)).trans_eq (by simp)

theorem seq_le (a : Job α) (f : α → Job β) {c b : ℕ} (h : a.ops ≤ c)
    (k : ∀ x, (f x).ops ≤ b) : (seqJ a f).ops ≤ c+b :=
  Nat.add_le_add h (k _)

theorem powers (N : ℕ) (h : 1 ≤ N) : N ≤ N^2 ∧ N^2 ≤ N^3 := by
  exact ⟨by simpa only [pow_one] using Nat.pow_le_pow_right h (show 1 ≤ 2 by decide),
    Nat.pow_le_pow_right h (by decide)⟩

/-- The tail L stores width minus one. Starting level 0 has width 1. -/
def seek : List ℕ → ℕ → Job ℕ
  | [], _ => ⟨0,2⟩
  | b::l, j =>
    if j ≤ b then ⟨0,5⟩ else
    let t := seek l (j-(b+1))
    ⟨t.val+1,t.ops+9⟩

theorem seek_le (l : List ℕ) (j : ℕ) : (seek l j).ops ≤ 2+9*l.length := by
  induction l generalizing j with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [seek,List.length_cons]
    split
    · dsimp; omega
    · dsimp; specialize ih (j-(b+1)); omega

def levels (n : ℕ) (L : List ℕ) := tab fun i : V n => seek (0::L) i.val

theorem zero_level (L : List ℕ) (i : V n) : (levels n L).val i = 0 ↔ i = 0 := by
  change (seek (0::L) i.val).val = 0 ↔ _
  rw [seek]
  rw [Fin.ext_iff]
  split
  · change (0 : ℕ) = 0 ↔ i.val = 0
    omega
  · change (seek L (i.val - 1)).val + 1 = 0 ↔ i.val = 0
    omega

/-- Collect the left level of every consecutive singleton pair, in input order. -/
def markScan : List ℕ → ℕ → ℕ → Job (List ℕ)
  | [], _, _ => ⟨[],2⟩
  | b::l, a, j =>
    let s := markScan l b (j+1)
    ⟨if a = 0 ∧ b = 0 then j::s.val else s.val,s.ops+12⟩

theorem marks_le (L : List ℕ) (a j : ℕ) :
    (markScan L a j).ops = 2+12*L.length ∧ (markScan L a j).val.length ≤ L.length := by
  induction L generalizing a j with
  | nil => simp [markScan]
  | cons b l ih =>
    obtain ⟨e,h⟩ := ih b (j+1)
    simp only [markScan,List.length_cons,e]
    split <;> try simp only [List.length_cons]
    all_goals omega

abbrev Board (n : ℕ) (α : Type) := V n → V n → α
abbrev Bits (w : ℕ) := Fin (G32.Cost.edgeCap w) → Fin 2

def bandCell (l : V n → ℕ) (i j : V n) : Bool :=
  decide (i < j ∧ l i ≤ l j + 1 ∧ l j ≤ l i + 1)

/-- Lexicographic upper triangle. Materialize row sizes, then prefix bases,
    then the in-row prefix at each cell. Padded bits need not be scanned. -/
def widths (l : V n → ℕ) := tab fun i =>
  addUp fun j => (⟨if bandCell l i j then 1 else 0,14⟩ : Job ℕ)
def bases (z : V n → ℕ) := tab fun i : V n =>
  addUp fun k => (⟨if k < i then z k else 0,5⟩ : Job ℕ)
def cell (l b : V n → ℕ) (bits : Bits w) (i j : V n) : Job Bool :=
  let t := addUp fun k => (⟨if k < j ∧ bandCell l i k then 1 else 0,18⟩ : Job ℕ)
  let a := b i + t.val
  ⟨bandCell l i j && (if h : a < G32.Cost.edgeCap w then bits ⟨a,h⟩ == 1 else false),
    t.ops + 26⟩
def upper (l : V n → ℕ) (bits : Bits w) :=
  seqJ (widths l) fun z => seqJ (bases z) fun b =>
  tab fun i => tab fun j => cell l b bits i j

def link (U : Board n Bool) (i j : V n) := decide (i ≠ j) && (U i j || U j i)
def graph (U : Board n Bool) : SimpleGraph (V n) where
  Adj i j := link U i j = true
  symm := ⟨by intro i j; simp [link,ne_comm,or_comm]⟩
  loopless := ⟨by intro i; simp [link]⟩
instance (U : Board n Bool) : DecidableRel (graph U).Adj :=
  fun i j => inferInstanceAs (Decidable (link U i j = true))

def decode (n : ℕ) (L : List ℕ) (bits : Bits w) :=
  seqJ (levels n L) fun l => seqJ (upper l bits) fun U =>
  seqJ (markScan L 0 0) fun m => (⟨(l,U,m),8⟩ : Job _)

theorem upper_le (l : V n → ℕ) (bits : Bits w) :
    (upper l bits).ops ≤ 150 * (n+1)^3 := by
  unfold upper widths bases tab addUp cell
  refine le_trans (seq_le _ _ (c := 4+(n+1)*(4+(n+1)*(14+8)+8))
    (b := (4+(n+1)*(4+(n+1)*(5+8)+8)) +
          (4+(n+1)*(4+(n+1)*(4+(n+1)*(18+8)+26+8)+8))) ?_ ?_) ?_
  · refine le_trans (loop_le _ _ (4+(n+1)*(14+8)) ?_) ?_
    · intro i
      refine le_trans (loop_le _ _ 14 (fun _ => le_rfl)) ?_
      simp [V]
    simp
  rotate_left
  · ring_nf
    omega
  intro z
  apply seq_le
  · apply le_trans (loop_le _ _ (4+(n+1)*(5+8)) ?_)
    · simp
    intro k
    apply le_trans (loop_le _ _ 5 (fun _ => le_rfl))
    simp [V]
  intro b
  apply le_trans (loop_le _ _ (4+(n+1)*(4+(n+1)*(18+8)+26+8)) ?_)
  · simp
  intro i
  apply le_trans (loop_le _ _ (4+(n+1)*(18+8)+26) ?_)
  · simp
  intro j
  apply Nat.add_le_add_right
  apply le_trans (loop_le _ _ 18 (fun _ => le_rfl))
  simp [V]

theorem decode_le (L : List ℕ) (bits : Bits w) (h : L.length ≤ n) :
    (decode n L bits).ops ≤ 220*(n+1)^3 := by
  have a : (levels n L).ops ≤ 4+(n+1)*(2+9*(n+1)+8) := by
    apply le_trans (loop_le _ _ (2+9*(n+1)) ?_)
    · simp
    intro i
    exact (seek_le _ _).trans (by simp only [List.length_cons]; omega)
  have b := upper_le (levels n L).val bits
  have c := (marks_le L 0 0).1
  change (levels n L).ops + ((upper (levels n L).val bits).ops +
    ((markScan L 0 0).ops + 8)) ≤ _
  obtain ⟨u,v⟩ := powers (n+1) (by omega)
  ring_nf at *
  omega

theorem inBand (l : V n → ℕ) (bits : Bits w) {i j : V n}
    (a : (graph (upper l bits).val).Adj i j) : l j ≤ l i + 1 := by
  change link _ _ _ = true at a
  have e (i j : V n) (h : (upper l bits).val i j = true) :
      l i ≤ l j + 1 ∧ l j ≤ l i + 1 := by
    change (bandCell l i j && _) = true at h
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2 with h|h
  · exact (e i j h).2
  · exact (e j i h).1
end Steps32
