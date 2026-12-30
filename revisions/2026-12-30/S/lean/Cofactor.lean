import Pivot
import Count25.Enumerate

namespace Trees32
open Matrix Count25 Count25.TreeDP
variable {n : ℕ}

def used (c : V n → V n) := Finset.univ.image c
def vacant (c : V n → V n) (i : V n) : ℤ := if i ∈ used c then 0 else 1
def dead (c : V n → V n) := diagonal (vacant c)

theorem active (c : V n → V n) (i : V n) : c i ∈ used c :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem drop {c : V n → V n} {a b : V n} (ha : a ∈ used c) (ne : a ≠ b) :
    used (relabel a b ∘ c) = (used c).erase b := by
  ext i
  rw [Finset.mem_erase]
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    simp only [Function.comp_apply, relabel]
    split
    · exact ⟨ne,ha⟩
    · exact ⟨by assumption,active c x⟩
  · rintro ⟨h,m⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by simp [relabel,h]⟩

theorem deadPush {c : V n → V n} {a b : V n}
    (ha : a ∈ used c) (hb : b ∈ used c) (ne : a ≠ b) :
    push a b (dead c) + pin b = dead (relabel a b ∘ c) := by
  ext i j
  simp only [dead, push, clearSlot, twist, of_apply, addTo, pin, square, unitAt,
    Matrix.add_apply, diagonal_apply, vacant, drop ha ne, Finset.mem_erase]
  by_cases ib : i = b
  · subst i
    by_cases jb : j = b
    · subst j
      simp
    · simp [Ne.symm jb,jb]
  by_cases jb : j = b
  · subst j
    simp [ib]
  simp only [ib,jb,ne,ne.symm,ha,hb,if_true,if_false,
    false_or,zero_mul,add_zero]
  split_ifs <;> grind

theorem pushScale (a b : V n) (t : ℤ) (M : Mat n) :
    push a b (t • M) = t • push a b M := by
  ext i j
  simp only [push, clearSlot, twist, addTo, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def lap (c : V n → V n) : List (V n × V n) → Mat n
  | [] => 0
  | (u,v)::es => link (c u) (c v) + lap c es

theorem pushLap {a b : V n} (ne : a ≠ b) (c : V n → V n) (es : List (V n × V n)) :
    push a b (lap c es) = lap (relabel a b ∘ c) es := by
  induction es with
  | nil =>
    ext i j
    simp [lap, push, clearSlot, twist, addTo]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    rw [lap, pushAdd, pushLink ne, ih]
    rfl

def state (t : ℤ) (r : V n) (c : V n → V n) (es : List (V n × V n)) :=
  lap c es + t • pin (c r) + dead c

theorem statePush {c : V n → V n} {a b : V n} (t : ℤ) (r : V n)
    (ha : a ∈ used c) (hb : b ∈ used c) (ne : a ≠ b) (es : List (V n × V n)) :
    push a b (state t r c es) + pin b = state t r (relabel a b ∘ c) es := by
  rw [state, pushAdd, pushAdd, pushLap ne, pushScale, pin, pushSq, shiftUnit ne,
    add_assoc _ (push a b (dead c)), deadPush ha hb ne]
  rfl

theorem terminal (t : ℤ) (r : V n) (c : V n → V n) :
    (state t r c []).det = t * (run (List.finRange _) r [] (Fin.val ∘ c) : ℤ) := by
  let d := fun i => if i = c r then t else vacant c i
  have eq : state t r c [] = diagonal d := by
    rw [state,lap,zero_add]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases e : i = c r
      · subst i
        simp [pin,square,unitAt,dead,d,vacant,active]
      · simp [pin,square,unitAt,dead,d,e]
    · simp only [pin,square,unitAt,dead,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,of_apply,diagonal_apply,if_neg h]
      split_ifs <;> grind
  rw [eq, det_diagonal, run]
  have e : ((List.finRange (n+1)).all fun v => (Fin.val ∘ c) v == (Fin.val ∘ c) r) = true ↔
      ∀ i, c i = c r := by
    simp [Fin.ext_iff]
  by_cases all : ∀ i, c i = c r
  · rw [if_pos (e.mpr all), Finset.prod_eq_single (c r)]
    · simp [d]
    · intro i _ ne
      have h : i ∉ used c := by
        intro hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        exact ne (all j)
      simp [d,ne,vacant,h]
    · simp
  · rw [if_neg (mt e.mp all)]
    push Not at all
    obtain ⟨i,hi⟩ := all
    rw [Finset.prod_eq_zero (Finset.mem_univ (c i)) (by simp [d,hi,vacant,active])]
    simp

theorem labels (c : V n → V n) (u v : V n) :
    Fin.val ∘ (relabel (c u) (c v) ∘ c) = merge (Fin.val ∘ c) u v := by
  funext i
  simp only [Function.comp_apply, relabel, merge, ← Fin.ext_iff]
  split <;> rfl

theorem recurrence (t : ℤ) (r : V n) (c : V n → V n) (es : List (V n × V n)) :
    (state t r c es).det = t * (run (List.finRange _) r es (Fin.val ∘ c) : ℤ) := by
  induction es generalizing c with
  | nil => exact terminal t r c
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have eq : state t r c ((u,v)::es) = link (c u) (c v) + state t r c es := by
      simp [state,lap,add_assoc]
    rw [eq,run]
    simp only [Function.comp_apply, ← Fin.ext_iff]
    by_cases h : c u = c v
    · have z : link (c u) (c v) = 0 := by ext; simp [link,h,square]
      rw [if_pos h,z,zero_add,ih]
    · rw [if_neg h,pivot h,statePush _ _ (active c u) (active c v) h,
        ih,ih,labels,Nat.cast_add,mul_add]

theorem pinned (t : ℤ) (r : V n) (es : List (V n × V n)) :
    (lap id es + t • pin r).det = t * (run (List.finRange _) r es Fin.val : ℤ) := by
  have z : dead (id : V n → V n) = 0 := by
    ext i j
    simp [dead,vacant,used,diagonal_apply]
  simpa [state,z] using recurrence t r id es

theorem cofactor (r : V n) (es : List (V n × V n)) :
    minor (lap id es) r = (run (List.finRange _) r es Fin.val : ℤ) := by
  have zero : (lap id es).det = 0 := by simpa using pinned 0 r es
  simpa [splitPin, zero] using pinned 1 r es

theorem matrixTree (r : V n) (es : List (V n × V n)) (hf : fresh es = true) :
    minor (lap id es) r = (tau (graph es) : ℤ) := by
  rw [cofactor, run_count _ r (fun i => List.mem_finRange i) es hf
    SimpleGraph.isAcyclic_bot rep_bot, count_start]

end Trees32
