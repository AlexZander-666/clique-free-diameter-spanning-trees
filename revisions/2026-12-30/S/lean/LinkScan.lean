import LinkGen
open Count25 G32.Cost G32Address Steps32
namespace Link32
variable {w : ℕ}

structure Row (w : ℕ) where
  a : Address w
  z : Description (w+(tailOf a).length)

def key (u : Row w) := (u.z.result.map Prod.snd).getD 0

def one (a : Address w) (d r : ℕ) : Job (Row w) :=
  let p := prepare a
  let v := Steps32.run p.val.1 p.val.2 d r
  ⟨⟨a,v.val⟩,p.ops+v.ops+16⟩

theorem one_le (a : Address w) (d r : ℕ) : (one a d r).ops ≤ 1136*allowance w := by
  have h := prepare_le a
  have t : (Steps32.run (tailOf a) a.2 d r).ops ≤ 920*allowance w :=
    budget _ _ _ _ (limits a).2.1
  have e := size_cost w
  change (prepare a).ops + (Steps32.run (tailOf a) a.2 d r).ops + 16 ≤ _
  omega

def collectRows (d r : ℕ) : List (Address w) → Job (List (Row w))
  | [] => ⟨[],4⟩
  | a::A =>
    let u := one a d r
    let t := collectRows d r A
    ⟨u.val::t.val,u.ops+t.ops+12⟩

theorem rows_ok (d r : ℕ) (A : List (Address w)) :
    (collectRows d r A).val = A.map (fun a => (one a d r).val) ∧
    (collectRows d r A).ops ≤ 4 + A.length*(1148*allowance w) := by
  induction A with
  | nil => simp [collectRows]
  | cons a A ih =>
    have t := one_le a d r
    have e := size_cost w
    rw [collectRows,List.length_cons,Nat.succ_mul]
    exact ⟨by simp [ih.1],by dsimp only; omega⟩

def largest : List (Row w) → ℚ
  | [] => 0
  | u::T => max (key u) (largest T)

theorem largest_le (T : List (Row w)) (q : ℚ) :
    largest T ≤ q ↔ 0 ≤ q ∧ ∀ u ∈ T, key u ≤ q := by
  induction T with
  | nil => simp [largest]
  | cons u T ih => simp only [largest,max_le_iff,ih,List.forall_mem_cons]; tauto

def retain (T : List (Row w)) : Job (ℚ × List (Row w)) :=
  let q := largest T
  ⟨(q,T.filter fun u => u.z.result.isSome && decide (key u = q)),
    12+20*T.length+28*T.length⟩

def scan (w d r : ℕ) : Job (ℚ × List (Row w)) :=
  seqJ (generate w) fun A => seqJ (collectRows d r A) retain

def table (w d r : ℕ) := (schedule w).map fun a => (one a d r).val
def count (w : ℕ) := if w = 0 then 1 else 6*4^(w-1)*2^edgeCap w

theorem once (w d r : ℕ) : (table w d r).map Row.a = schedule w ∧
    ((table w d r).map Row.a).Nodup ∧ (table w d r).length = count w := by
  have e : (table w d r).map Row.a = schedule w := by
    simp [table,one,Function.comp_def]
  rw [e]
  exact ⟨rfl,(visits_once w).1,(List.length_map _).trans (visits_once w).2.1⟩

theorem total (w d r : ℕ) :
    (scan w d r).ops ≤ count w * (2020*allowance w) := by
  obtain ⟨e,t⟩ := gen_ok w
  have p : 1 ≤ count w := by change 0 < count w; unfold count; split <;> positivity
  have h : 1 ≤ allowance w := by have := size_cost w; omega
  have z := Nat.mul_le_mul_left (count w) h
  obtain ⟨u,v⟩ := rows_ok d r (schedule w)
  have l : (schedule w).length = count w := (visits_once w).2.1
  rw [l] at t v
  unfold scan seqJ
  dsimp only
  rw [e]
  change (generate w).ops + ((collectRows d r (schedule w)).ops +
    (12+20*(collectRows d r (schedule w)).val.length+
       28*(collectRows d r (schedule w)).val.length)) ≤ _
  rw [u,List.length_map,l]
  rw [mul_left_comm (count w) 1148] at v
  rw [mul_left_comm (count w) 2020]
  omega

theorem read_scan (w d r : ℕ) : (scan w d r).val = (retain (table w d r)).val := by
  change (retain (collectRows d r (generate w).val).val).val = _
  rw [(gen_ok w).1,(rows_ok _ _ _).1]
  rfl

theorem best_le (w d r : ℕ) (q : ℚ) :
    (scan w d r).val.1 ≤ q ↔ 0 ≤ q ∧
      ∀ a ∈ schedule w, key (one a d r).val ≤ q := by
  rw [read_scan]
  change largest (table w d r) ≤ q ↔ _
  rw [largest_le]
  simp only [table,List.forall_mem_map]

theorem ties (d r : ℕ) (u : Row w) :
    u ∈ (scan w d r).val.2 ↔
      u.a ∈ schedule w ∧ u = (one u.a d r).val ∧
      u.z.result.isSome ∧ key u = (scan w d r).val.1 := by
  rw [read_scan]
  change u ∈ List.filter _ (table w d r) ↔ _
  rw [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨a,n,rfl⟩ := List.mem_map.mp m
    exact ⟨n,rfl,h⟩
  · rintro ⟨n,e,h⟩
    exact ⟨List.mem_map.mpr ⟨u.a,n,e.symm⟩,h⟩
end Link32
