import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace Trees32
open Matrix
variable {n : ℕ}
abbrev V (n : ℕ) := Fin (n+1)
abbrev Mat (n : ℕ) := Matrix (V n) (V n) ℤ

def unitAt (a i : V n) : ℤ := if i = a then 1 else 0
def square (f : V n → ℤ) : Mat n := Matrix.of fun i j => f i * f j
def pin (a : V n) := square (unitAt a)
def link (a b : V n) := square (unitAt a - unitAt b)
def minor (M : Mat n) (b : V n) := (M.submatrix b.succAbove b.succAbove).det

theorem splitPin (M : Mat n) (b : V n) :
    (M + pin b).det = M.det + minor M b := by
  have e : M + pin b = M.updateRow b (M b + unitAt b) := by
    ext i j
    by_cases h : i = b
    · subst i
      simp [pin, square, unitAt, updateRow_apply]
    · simp [pin, square, unitAt, updateRow_apply, h]
  rw [e, det_updateRow_add, updateRow_eq_self, det_succ_row (M.updateRow b (unitAt b)) b]
  rw [Finset.sum_eq_single b]
  · have sub : (M.updateRow b (unitAt b)).submatrix b.succAbove b.succAbove =
        M.submatrix b.succAbove b.succAbove := by
      ext i j
      simp [updateRow_apply, Fin.succAbove_ne]
    rw [sub, pow_add, ← mul_pow]
    simp [minor, updateRow_apply, unitAt]
  · intro i _ h
    simp [updateRow_apply, unitAt, h]
  · simp

def addTo (a b : V n) (f : V n → ℤ) (i : V n) : ℤ :=
  if i = a then f a + f b else f i
def twist (a b : V n) (M : Mat n) : Mat n :=
  Matrix.of fun i j => addTo a b (fun k => addTo a b (M k) j) i

theorem twistDet {a b : V n} (ne : a ≠ b) (M : Mat n) :
    (twist a b M).det = M.det := by
  let N := M.updateCol a (fun k => M k a + M k b)
  have h : twist a b M = N.updateRow a (N a + N b) := by
    ext i j
    simp only [twist, of_apply, N, updateRow_apply, updateCol_apply, Pi.add_apply, addTo]
  rw [h, det_updateRow_add_self N ne]
  exact det_updateCol_add_self M ne

theorem twistAdd (a b : V n) (M N : Mat n) :
    twist a b (M + N) = twist a b M + twist a b N := by
  ext i j
  simp only [twist, of_apply, addTo, Matrix.add_apply]
  split_ifs <;> ring

theorem twistSq (a b : V n) (f : V n → ℤ) :
    twist a b (square f) = square (addTo a b f) := by
  ext i j
  simp only [twist, square, of_apply, addTo]
  split_ifs <;> ring

theorem twistLink {a b : V n} (ne : a ≠ b) :
    twist a b (link a b) = pin b := by
  have e : addTo a b (unitAt a - unitAt b) = -unitAt b := by
    funext i
    by_cases h : i = a
    · subst i
      simp [addTo, unitAt, ne, ne.symm]
    · simp [addTo, unitAt, h]
  rw [link, twistSq, e]
  ext
  simp [pin, square]

def clearSlot (b : V n) (M : Mat n) : Mat n :=
  Matrix.of fun i j => if i = b ∨ j = b then 0 else M i j

theorem clearAdd (b : V n) (M N : Mat n) :
    clearSlot b (M + N) = clearSlot b M + clearSlot b N := by
  ext i j
  simp only [clearSlot, of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem restored (M : Mat n) (b : V n) :
    (clearSlot b M + pin b).det = minor M b := by
  have z : (clearSlot b M).det = 0 := by
    rw [det_succ_row _ b]
    simp [clearSlot]
  have s : (clearSlot b M).submatrix b.succAbove b.succAbove =
      M.submatrix b.succAbove b.succAbove := by
    ext i j
    simp [clearSlot, Fin.succAbove_ne]
  rw [splitPin, z, zero_add, minor, s]
  rfl

def push (a b : V n) (M : Mat n) := clearSlot b (twist a b M)

theorem pivot {a b : V n} (ne : a ≠ b) (M : Mat n) :
    (link a b + M).det = M.det + (push a b M + pin b).det := by
  rw [← twistDet ne (link a b + M), twistAdd, twistLink ne, add_comm (pin b),
      splitPin, twistDet ne, push, restored]

theorem pushAdd (a b : V n) (M N : Mat n) :
    push a b (M + N) = push a b M + push a b N := by
  rw [push, twistAdd, clearAdd]
  rfl

def relabel (a b i : V n) := if i = b then a else i

def shift (a b : V n) (f : V n → ℤ) (i : V n) :=
  if i = b then 0 else addTo a b f i

theorem pushSq (a b : V n) (f : V n → ℤ) :
    push a b (square f) = square (shift a b f) := by
  rw [push, twistSq]
  ext i j
  simp only [clearSlot, square, shift, of_apply]
  split_ifs <;> simp_all

theorem shiftUnit {a b : V n} (ne : a ≠ b) (u : V n) :
    shift a b (unitAt u) = unitAt (relabel a b u) := by
  funext i
  simp only [shift, addTo, relabel, unitAt]
  split_ifs <;> grind

theorem pushLink {a b : V n} (ne : a ≠ b) (u v : V n) :
    push a b (link u v) = link (relabel a b u) (relabel a b v) := by
  have e : shift a b (unitAt u - unitAt v) = shift a b (unitAt u) - shift a b (unitAt v) := by
    funext i
    simp only [shift, addTo, Pi.sub_apply]
    split_ifs <;> ring
  rw [link, pushSq, e, shiftUnit ne, shiftUnit ne]
  rfl
end Trees32
