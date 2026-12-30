import G32Read
open Count25 G32.Cost
namespace G32Address

def flagBit (b : Bool) : Bits := if b then [1] else []

theorem strip_bit (b : Bool) (B : Bits) : strip b (flagBit b ++ B) = some B := by
  cases b <;> rfl

def used : Bool → Runs → ℕ
  | b, [] => (flagBit b).length
  | b, (L,c)::R => (flagBit b).length + ((edges 0 0 L).length + used c R)

def SmallRuns (R : Runs) := ∀ p ∈ R, 0 < p.1.sum ∧ p.1.length ≤ p.1.sum + 1

theorem parsed_small (t : Fin 3) (s : List (Fin 4)) : SmallRuns (parse t s) := by
  induction s with
  | nil =>
    by_cases h : t = 0 <;> simp [SmallRuns,parse,start,h]
  | cons c s ih =>
    obtain ⟨a,L,b,R,h⟩ := (parsed t s).1
    change SmallRuns (step c (parse t s))
    rw [h] at ih ⊢
    rw [step]
    split_ifs <;> simp [SmallRuns] at ih ⊢ <;> grind

theorem shape_small {w : ℕ} (a : Address w) : SmallRuns (shape a) := by
  unfold shape
  split
  · simp [SmallRuns]
  · exact parsed_small _ _

theorem used_le (b : Bool) (R : Runs) (h : SmallRuns R) :
    2 * used b R ≤ units R * (units R + 11) + 2 := by
  have bit (c) : (flagBit c).length ≤ 1 := by cases c <;> decide
  induction R generalizing b with
  | nil =>
    rw [used]
    have := bit b
    omega
  | cons p R ih =>
    rcases p with ⟨L,c⟩
    have a : 0 < L.sum ∧ L.length ≤ L.sum+1 := h _ (List.mem_cons_self ..)
    have t := ih c fun _ m => h _ (List.mem_cons_of_mem _ m)
    have q := charge 0 L
    rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at q
    have e : units ((L,c)::R) = L.sum + units R := rfl
    rw [used,Nat.mul_add,Nat.mul_add,edge_len,e]
    have alg : (L.sum+units R)*(L.sum+units R+11)+2 =
        L.sum*(L.sum+5) + 6*L.sum + units R*(units R+11) + 2 + 2*L.sum*units R := by ring
    rw [alg]
    have := bit b
    omega

theorem used_cap {w : ℕ} (a : Address w) : used (first a) (shape a) ≤ edgeCap w := by
  have h := used_le (first a) (shape a) (shape_small a)
  rw [shape_units] at h
  unfold edgeCap
  rw [show w*(w+5) + 2*(3*w+1) = w*(w+11)+2 by ring]
  omega

theorem strip_more (b : Bool) (D S : Bits) (n : (flagBit b).length ≤ D.length) :
    strip b (D ++ S) = (strip b D).map (· ++ S) := by
  cases b
  · rfl
  cases D with
  | nil => contradiction
  | cons d D =>
    simp [strip]

theorem read_padding (b : Bool) (R : Runs) (D S : Bits) (n : used b R ≤ D.length) :
    read b R (D ++ S) = read b R D := by
  induction R generalizing b D with
  | nil =>
    rw [read,read,strip_more b D S n]
    cases strip b D <;> rfl
  | cons p R ih =>
    rcases p with ⟨L,c⟩
    rw [used] at n
    rw [read,read,strip_more b D S (by omega)]
    cases e : strip b D with
    | none => rfl
    | some T =>
      have eq : D = flagBit b ++ T := by
        cases b
        · simp [strip] at e; subst D; rfl
        cases D with
        | nil => simp [strip] at e
        | cons d D =>
          simp [strip] at e
          obtain ⟨rfl,rfl⟩ := e; rfl
      rw [eq,List.length_append] at n
      simp only [Option.map_some,List.take_append_of_le_length
        (show (edges 0 0 L).length ≤ T.length by omega),List.drop_append_of_le_length
        (show (edges 0 0 L).length ≤ T.length by omega)]
      rw [ih c _ (by rw [List.length_drop]; omega)]

theorem read_step (b c : Bool) (R : Runs) (L : List ℕ) (B T : Bits) {P S}
    (n : B.length = (edges 0 0 L).length) (a : piece L B = some P)
    (h : read c R T = some S) :
    read b ((L,c)::R) (flagBit b ++ (B ++ T)) = some (P::S) := by
  rw [read,strip_bit]
  simp [← n,a,h]

end G32Address
