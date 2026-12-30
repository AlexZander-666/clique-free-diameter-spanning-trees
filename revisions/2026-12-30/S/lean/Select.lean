import Cofactor
import Mathlib.Data.List.Sublists

open Count25 Count25.TreeDP
namespace Trees32
variable {n : ℕ}

def accept : List (V n × V n) → (V n → V n) → Bool
  | [], _ => true
  | (u,v)::es, c =>
    if c u = c v then false else accept es (relabel (c u) (c v) ∘ c)

def choose (k : ℕ) (es : List (V n × V n)) (c : V n → V n) :=
  (List.sublistsLen k es).countP fun s => accept s c

theorem available (c : V n → V n) (u v : V n) (h : c u ≠ c v) :
    (used (relabel (c u) (c v) ∘ c)).card + 1 = (used c).card := by
  rw [drop (active c u) h, Finset.card_erase_add_one (active c v)]

theorem singleLabel (c : V n → V n) (r : V n) :
    (used c).card = 1 ↔ ∀ i, c i = c r := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a,h⟩
    have e (i) : c i = a := Finset.mem_singleton.mp (h ▸ active c i : c i ∈ ({a} : Finset (V n)))
    exact fun i => (e i).trans (e r).symm
  · intro h
    refine ⟨c r,?_⟩
    ext i
    rw [Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact h j
    · rintro rfl
      exact active c r

theorem chooseRun (r : V n) (es : List (V n × V n)) (c : V n → V n) (k : ℕ)
    (hk : (used c).card = k + 1) :
    choose k es c = run (List.finRange _) r es (Fin.val ∘ c) := by
  induction es generalizing c k with
  | nil =>
    have e : ((List.finRange (n+1)).all fun v => (Fin.val ∘ c) v == (Fin.val ∘ c) r) = true ↔
        k = 0 := by
      rw [← Nat.add_left_inj (n := 1), ← hk, zero_add, singleLabel c r]
      simp [Fin.ext_iff]
    rw [run, if_congr e rfl rfl]
    cases k <;> simp [choose,List.sublistsLen_zero,List.sublistsLen_succ_nil,accept]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    rw [run]
    simp only [Function.comp_apply, ← Fin.ext_iff]
    by_cases h : c u = c v
    · rw [if_pos h, ← ih c k hk]
      cases k with
      | zero => simp [choose,List.sublistsLen_zero]
      | succ j =>
        simp [choose,List.sublistsLen_succ_cons,List.countP_map,Function.comp_def,accept,h]
    · have diff := available c u v h
      have pos : 0 < (used (relabel (c u) (c v) ∘ c)).card :=
        Finset.card_pos.mpr ⟨_,active _ r⟩
      cases k with
      | zero => omega
      | succ j =>
        rw [if_neg h, ← labels, ← ih c _ hk, ← ih _ j (by omega)]
        simp [choose,List.sublistsLen_succ_cons,List.countP_map,Function.comp_def,accept,h]

theorem fixedSize (es : List (V n × V n)) :
    choose n es id = Count25.TreeDP.eval es := by
  simpa [Count25.TreeDP.eval] using chooseRun (0 : V n) es id n (by simp [used,V])

theorem sameScore (r : V n) (es : List (V n × V n)) (hf : fresh es = true) :
    choose n es id = tau (graph es) ∧
    minor (lap id es) r = (choose n es id : ℤ) := by
  rw [fixedSize, matrixTree r es hf, eval_correct es hf]
  exact ⟨rfl,rfl⟩
end Trees32
