import Cost

namespace G32Address
open G32.Cost

/-- One actual piece: tail excesses (the starting singleton is implicit),
    then the bit saying whether a bridge follows it. -/
abbrev Runs := List (List ℕ × Bool)
def start (t : Fin 3) : Runs :=
  [(if t = 0 then [1] else [1,0], decide (t = 2))]
def step (c : Fin 4) : Runs → Runs
  | (a::L,b)::R =>
    if c = 0 then ((a+1)::L,b)::R
    else if c = 1 then (1::a::L,b)::R
    else ([1,0],decide (c = 3))::(a::L,b)::R
  | _ => []
def parse (t : Fin 3) (s : List (Fin 4)) := s.foldr step (start t)

def units (R : Runs) := (R.map fun p => p.1.sum).sum

theorem parsed (t : Fin 3) (s : List (Fin 4)) :
    (∃ a L b R, parse t s = ((a+1)::L,b)::R) ∧ units (parse t s) = s.length+1 := by
  induction s with
  | nil =>
    by_cases h : t = 0
    · exact ⟨⟨0,[],decide (t = 2),[],by simp [parse,start,h]⟩,by simp [parse,start,h,units]⟩
    · exact ⟨⟨0,[0],decide (t = 2),[],by simp [parse,start,h]⟩,by simp [parse,start,h,units]⟩
  | cons c s ih =>
    obtain ⟨⟨a,L,b,R,h⟩,n⟩ := ih
    rw [h] at n
    change (∃ a L b R, step c (parse t s) = ((a+1)::L,b)::R) ∧ units (step c (parse t s)) = _
    rw [h,step]
    split
    · exact ⟨⟨a+1,L,b,R,rfl⟩,by simp [units] at n ⊢; omega⟩
    split
    · exact ⟨⟨0,_,b,R,rfl⟩,by simp [units] at n ⊢; omega⟩
    exact ⟨⟨0,[0],_,_,rfl⟩,by simp [units] at n ⊢; omega⟩

def Readable (R : Runs) := ∃ t s, parse t s = R

theorem more {R : Runs} (h : Readable R) (c : Fin 4) : Readable (step c R) := by
  obtain ⟨t,s,rfl⟩ := h
  exact ⟨t,c::s,rfl⟩

theorem bump {L : List ℕ} {b : Bool} {R : Runs}
    (h : Readable ((1::L,b)::R)) (n : ℕ) : Readable (((n+1)::L,b)::R) := by
  induction n with
  | zero => exact h
  | succ n ih => exact more ih 0

/-- A zero excess is allowed only at the terminal singleton.
    Without that singleton the piece ends the entire diagram. -/
def Valid (L : List ℕ) (b : Bool) (R : Runs) :=
  0 < L.sum ∧ (∀ i, L[i]? = some 0 → i+1 = L.length) ∧
  (L[L.length-1]? = some 0 ∨ (b = false ∧ R = []))

theorem prepend {L : List ℕ} {b : Bool} {R : Runs}
    (ok : Valid L b R) (rest : R = [] ∨ Readable R) :
    Readable ((L,b)::R) := by
  induction L with
  | nil => simp [Valid] at ok
  | cons a L ih =>
    obtain ⟨pos,inner,last⟩ := ok
    have p : 0 < a := by
      by_contra! e
      have h := inner 0 (by simp [show a = 0 by omega])
      simp at h
      simp [h] at pos
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    apply bump
    cases L with
    | nil =>
      simp at last
      obtain ⟨rfl,rfl⟩ := last
      exact ⟨0,[],rfl⟩
    | cons x xs =>
      by_cases z : x = 0
      · subst x
        have e := inner 1 rfl
        simp at e
        subst xs
        rcases rest with rfl | ⟨t,s,rfl⟩
        · cases b
          · exact ⟨1,[],rfl⟩
          · exact ⟨2,[],rfl⟩
        · obtain ⟨k,L,c,T,h⟩ := (parsed t s).1
          rw [h]
          have m : Readable (((k+1)::L,c)::T) := ⟨t,s,h⟩
          cases b
          · exact more m 2
          · exact more m 3
      · have v : Valid (x::xs) b R := by
          refine ⟨by simp; omega, fun i hi => ?_, ?_⟩
          · exact Nat.succ.inj (inner (i+1) hi)
          · simpa using last
        exact more (ih v) 1

variable {w : ℕ}
def shape (a : Address w) : Runs :=
  if w = 0 then [] else parse a.1.1.2 (List.ofFn a.1.2)
def first (a : Address w) : Bool := if w = 0 then true else decide (a.1.1.1 = 1)
def signs (b : Bool) (R : Runs) : List Bool := b :: R.map Prod.snd
def mark (a : Address w) (i : Fin (w+1)) : Bool :=
  ((signs (first a) (shape a))[i.val]?).getD false

theorem shape_units (a : Address w) : units (shape a) = w := by
  unfold shape
  split
  · subst w; rfl
  · rw [(parsed _ _).2,List.length_ofFn]; omega

theorem shape_surj {R : Runs} (u : units R = w) (h : Readable R) (b : Bool)
    (bits : Fin (edgeCap w) → Fin 2) :
    ∃ a : Address w, shape a = R ∧ first a = b ∧ a.2 = bits := by
  obtain ⟨t,s,rfl⟩ := h
  rw [(parsed _ _).2] at u
  subst w
  exact ⟨(((if b then 1 else 0,t),s.get),bits),
    by simp [shape],by cases b <;> rfl,rfl⟩

theorem unused_false (a : Address w) (i : Fin (w+1)) (h : (shape a).length < i.val) :
    mark a i = false := by
  unfold mark
  rw [List.getElem?_eq_none (by simp [signs]; omega)]
  rfl
end G32Address
