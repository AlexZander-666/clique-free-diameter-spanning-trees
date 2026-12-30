import LinkScan
open G32Address G32.Cost Steps32
namespace Link32

/-- The persistent word cell is the head and a pointer to its tail.
    Traverse this representation once to obtain each digit array. -/
theorem word_cell {q n : ℕ} (head : Fin q) (t : Fin n → Fin q) :
    List.ofFn (Fin.cons head t : Fin (n+1) → Fin q) = head :: List.ofFn t :=
  List.ofFn_cons _ _

def parseJob (t : Fin 3) : List (Fin 4) → Job Runs
  | [] => ⟨start t,32⟩
  | d::D =>
    let a := parseJob t D
    ⟨step d a.val,a.ops+64⟩

theorem parse_ops (t : Fin 3) (s : List (Fin 4)) :
    parseJob t s = ⟨parse t s,32+64*s.length⟩ := by
  induction s with
  | nil => rfl
  | cons d D ih =>
    rw [parseJob,ih,List.length_cons,mul_add,mul_one,← add_assoc]; rfl

def emitWidths : Bool → Runs → Job (List ℕ)
  | b, [] => ⟨gap b,16+20*(gap b).length⟩
  | b, (L,c)::R =>
    let t := emitWidths c R
    ⟨gap b ++ (L ++ t.val),t.ops+28+20*(gap b).length+20*L.length⟩

theorem emit_ops (b : Bool) (R : Runs) : emitWidths b R =
    ⟨flat b R,16+28*R.length+20*(flat b R).length⟩ := by
  induction R generalizing b with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨L,c⟩
    rw [emitWidths,ih,flat,List.length_append,List.length_append,List.length_cons]
    dsimp only
    congr 1
    omega

def unpack {w : ℕ} (a : Address w) : Job (List ℕ × Steps32.Bits w) :=
  let t : Job Runs := if w = 0 then ⟨[],32⟩ else parseJob a.1.1.2 (List.ofFn a.1.2)
  let m := emitWidths (first a) t.val
  let v := (List.ofFn a.2).toArray
  let data : Steps32.Bits w := fun i => v[i.val]'(by simp [v])
  ⟨(m.val,data),48+t.ops+m.ops+20*v.size⟩

theorem unpack_eq {w : ℕ} (a : Address w) : unpack a = prepare a := by
  have eq : (if w = 0 then (⟨[],32⟩ : Job Runs) else parseJob a.1.1.2 (List.ofFn a.1.2))
      = ⟨shape a,32+64*(w-1)⟩ := by
    unfold shape
    split
    · subst w; rfl
    · rw [parse_ops,List.length_ofFn]
  unfold unpack prepare
  simp only [eq,emit_ops,tailOf,List.size_toArray,List.length_ofFn]
  congr 1
  · congr 1
    funext i
    simp
  · omega

theorem materialized {w : ℕ} (a : Address w) (d r : ℕ) :
    (one a d r).ops = (unpack a).ops +
      (Steps32.run (unpack a).val.1 (unpack a).val.2 d r).ops + 16 := by
  rw [unpack_eq]; rfl
end Link32
