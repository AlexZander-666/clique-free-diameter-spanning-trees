import LinkRead
import Gate
open G32Address G32.Cost Count25 Count25.Layout Count25.Rule Steps32
namespace Link32
noncomputable section
def place : List Net → Flags → ℕ → ℕ
  | _,_,0 => 0
  | [],_,_+1 => 0
  | P::M,p,i+1 => floorVec p 0 + P.ht + place M (Layout.next p) i

def ids : ℕ → Flags → List ℕ
  | 0,_ => []
  | n+1,p => (if p 0 then [0] else []) ++ (ids n (Layout.next p)).map Nat.succ

theorem id_mem (n : ℕ) (p : Flags) (i : ℕ) : i ∈ ids n p ↔ i < n ∧ p i = true := by
  induction n generalizing p i with
  | zero => simp [ids]
  | succ n ih =>
    rw [ids]
    cases i <;> cases a : p 0 <;> simp [ih,Layout.next]

theorem id_nd (n : ℕ) (p : Flags) : (ids n p).Nodup := by
  induction n generalizing p with
  | zero => exact List.nodup_nil
  | succ n ih =>
    have t := List.Nodup.map Nat.succ_injective (ih (Layout.next p))
    rw [ids]
    cases a : p 0 <;> simp [t]

def cuts (M : List Net) (p : Flags) (j : ℕ) :=
  (ids (M.length+1) p).map (fun i => j+place M p i)

theorem cut_cons (P : Net) (M : List Net) (p : Flags) (j : ℕ) :
    cuts (P::M) p j = (if p 0 then [j] else []) ++
      cuts M (Layout.next p) (j + floorVec p 0 + P.ht) := by
  unfold cuts
  rw [List.length_cons,ids,List.map_append,List.map_map]
  congr 1
  · cases p 0 <;> simp [place]
  · apply List.map_congr_left
    intro i _
    simp [place,Nat.add_assoc]

theorem no_inner (L T : List ℕ) (j a : ℕ)
    (inner : ∀ i, L[i]? = some 0 → i+1 = L.length)
    (head : a ≠ 0 ∨ L[0]? ≠ some 0)
    (last : (a::L).getLast (by simp) = 0 ∨ T = []) :
    (markScan (L++T) a j).val = (markScan T 0 (j+L.length)).val := by
  induction L generalizing a j with
  | nil =>
    rcases last with z|rfl
    · change a = 0 at z
      subst a; rfl
    · rfl
  | cons b L ih =>
    have h : ¬(a = 0 ∧ b = 0) := by
      rintro ⟨rfl,rfl⟩
      exact head.elim (· rfl) (· rfl)
    have z : b ≠ 0 ∨ L[0]? ≠ some 0 := by
      by_cases e : b = 0
      · subst b
        have k := inner 0 rfl
        simp at k
        subst L; exact .inr (by decide)
      · exact .inl e
    rw [List.cons_append,markScan]
    simp only [if_neg h]
    rw [ih (j+1) b (fun i m => Nat.succ.inj (inner (i+1) m)) z last,List.length_cons]
    rw [show j+1+L.length = j+(L.length+1) by omega]

theorem no_piece {L : List ℕ} {c : Bool} {R : Runs} (v : Valid L c R) (j : ℕ) :
    (markScan (L++flat c R) 0 j).val = (markScan (flat c R) 0 (j+L.length)).val := by
  apply no_inner _ _ _ _ v.2.1
  · right
    intro e
    have m := v.2.1 0 e
    have t := v.1
    cases L with
    | nil => contradiction
    | cons a L =>
      simp at m e
      simp [m,e] at t
  · rcases v.2.2 with z|⟨rfl,rfl⟩
    · left
      cases L with
      | nil => contradiction
      | cons a L =>
        exact (List.getLast_eq_getElem (l := a::L) (by simp)).trans
          (Option.some.inj ((List.getElem?_eq_getElem (by simp :
            (a::L).length-1 < (a::L).length)).symm.trans z))
    · right; rfl

theorem piece_height {P : Net} {L : List ℕ} {B : G32Address.Bits}
    (e : piece L B = some P) : P.ht = L.length := by
  unfold piece at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    exact (h.dist _).trans (end_level L)
  contradiction

theorem scan_list {R : Runs} {b : Bool} {B : G32Address.Bits} {M : List Net}
    (p : Proper R) (e : G32Address.read b R B = some M) (j : ℕ) :
    (markScan (flat b R) 0 j).val = cuts M (signal b R) j := by
  induction R generalizing b B M j with
  | nil =>
    rw [G32Address.read] at e
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
    cases b <;> rfl
  | cons q R ih =>
    rcases q with ⟨L,c⟩
    rw [G32Address.read] at e
    split at e
    case h_1 => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨P,u,S,t,rfl⟩ := e
    rw [cut_cons,piece_height u,flat]
    have a := fun k => (no_piece p.1 k).trans (ih p.2 t (k+L.length))
    cases b
    · exact a j
    · exact congrArg (List.cons j) (a (j+1))

theorem scan_marks {w : ℕ} {a : Address w} {Y : Code w} (e : G32Address.decode a = some Y) :
    (markScan (tailOf a) 0 0).val = (ids (Y.1.length+1) (flags Y.2)).map (place Y.1 (flags Y.2)) := by
  unfold G32Address.decode at e
  obtain ⟨M,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have f : flags (mark a) = signal (first a) (shape a) := by
    funext i
    rw [flags]
    split
    · rfl
    next u =>
      unfold signal
      rw [List.getElem?_eq_none (by simp only [signs,List.length_cons,List.length_map]; have := limits a; omega)]
      rfl
  simpa only [tailOf,cuts,zero_add,f] using scan_list (shape_proper a) h 0
end
end Link32
