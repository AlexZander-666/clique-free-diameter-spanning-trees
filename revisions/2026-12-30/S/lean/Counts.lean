import Shapes
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace Orb
open Finset
variable {d : ℕ}

/-- s=d-2, k=2 orders the two ends, k=1 leaves the ends labelled.
    The missing middle run is b=d-1-a-c. -/
abbrev Rows (s k : ℕ) := Σ i : Fin (s/k), Fin (s-k*(i.val+1)+1)

theorem rowSum (s k n : ℕ) (hn : k*n ≤ s) :
    2 * (∑ i ∈ range n, (s-k*(i+1)+1)) + k*n*(n+1) = 2*n*(s+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih ((Nat.mul_le_mul_left k (Nat.le_succ _)).trans hn)
    rw [sum_range_succ]
    have e : s-k*(n+1)+1 + k*(n+1) = s+1 := by omega
    calc
      _ = (2 * (∑ i ∈ range n, (s-k*(i+1)+1)) + k*n*(n+1)) +
          2*(s-k*(n+1)+1 + k*(n+1)) := by ring
      _ = _ := by rw [prev,e]; ring

theorem rowsCount (s k : ℕ) :
    2 * Nat.card (Rows s k) + k*(s/k)*(s/k+1) = 2*(s/k)*(s+1) := by
  unfold Rows
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (congrArg (fun t => 2*t + k*(s/k)*(s/k+1))
    (Fin.sum_univ_eq_sum_range (fun i => s-k*(i+1)+1) (s/k))).trans
      (rowSum _ _ _ (Nat.mul_div_le ..))

theorem ordered (s : ℕ) : Nat.card (Rows s 2) = s^2/4 := by
  have h := rowsCount s 2
  let n := s/2
  change 2 * _ + 2*n*(n+1) = 2*n*(s+1) at h
  have e : s = 2*n ∨ s = 2*n+1 := by unfold n; omega
  rcases e with e|e <;> rw [e] at h ⊢ <;> ring_nf at h ⊢ <;> omega

theorem labelled (s : ℕ) : Nat.card (Rows (s-1) 1) = s.choose 2 := by
  rw [Nat.choose_two_right]
  cases s with
  | zero => simp [Rows]
  | succ s =>
    have h := rowsCount s 1
    simp only [Nat.div_one, one_mul] at h
    rw [Nat.add_sub_cancel]
    ring_nf at h ⊢
    omega

theorem halfSum (s : ℕ) :
    (s.choose 2 + s/2)/2 = s^2/4 := by
  rw [Nat.choose_two_right]
  cases s with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel]
    have even : (n+1)*n % 2 = 0 := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> rw [Nat.mul_mod, Nat.add_mod,h]
    ring_nf at even ⊢
    omega

def sepEnd (d : ℕ) (i : Rows (d-2) 2) : Ends d :=
  have h := i.1.isLt
  have g : i.2.val < d-2-2*(i.1.val+1)+1 := i.2.isLt
  ⟨i.1.val+1,i.1.val+1+i.2.val,by omega,by omega,by omega⟩

def sepIndex (x : Ends d) (room : x.a+x.c ≤ d-2) (order : x.a ≤ x.c) : Rows (d-2) 2 :=
  have := x.left
  ⟨⟨x.a-1,by omega⟩,⟨x.c-x.a,show x.c-x.a < d-2-2*(x.a-1+1)+1 by omega⟩⟩

theorem sepLeft (x : Ends d) (room : x.a+x.c ≤ d-2) (order : x.a ≤ x.c) :
    sepEnd d (sepIndex x room order) = x :=
  have := x.left
  Ends.ext _ _ (by simp only [sepEnd,sepIndex]; omega) (by simp only [sepEnd,sepIndex]; omega)

theorem sepRoom (i : Rows (d-2) 2) :
    (sepEnd d i).a+(sepEnd d i).c ≤ d-2 ∧ (sepEnd d i).a ≤ (sepEnd d i).c :=
  have h := i.1.isLt
  have g : i.2.val < d-2-2*(i.1.val+1)+1 := i.2.isLt
  by simp only [sepEnd]; omega

theorem sepInj : Function.Injective (sepEnd d) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have a := congrArg Ends.a h
  have c := congrArg Ends.c h
  simp only [sepEnd] at a c
  have e : i = k := Fin.ext (by omega)
  subst k
  exact congrArg (Sigma.mk i) (Fin.ext (by omega))

/-- Exactly n isomorphism classes by complete, irredundant representatives. -/
def Census {A I : Type} (ok : A → Prop) (graph : A → Band d)
    (rep : I → A) (n : ℕ) : Prop :=
  Nat.card I = n ∧ (∀ i, ok (rep i)) ∧
    (∀ x, ok x → ∃ i, Nonempty ((graph x).G ≃g (graph (rep i)).G)) ∧
    (∀ i j, Nonempty ((graph (rep i)).G ≃g (graph (rep j)).G) → i = j)

theorem sorted (x y : Ends d) (a : x.a ≤ x.c) (b : y.a ≤ y.c)
    (h : x = y ∨ x.flip = y) : x = y :=
  h.elim id fun e => by
    subst y
    simp only [Ends.flip] at b
    exact x.ext x.flip (le_antisymm a b) (le_antisymm b a)

theorem separated (hd : 4 ≤ d) :
    Census (fun x : Ends d => x.a+x.c ≤ d-2) (fun x => x.pairs false false)
      (sepEnd d) ((d-2)^2/4) := by
  have h : 3 ≤ d := by omega
  refine ⟨ordered _,fun i => (sepRoom i).1,?_,fun i j e => sepInj
    (sorted _ _ (sepRoom i).2 (sepRoom j).2 ((Ends.pairsIso _ _ h _ _).mp e))⟩
  intro x hx
  rcases le_total x.a x.c with le|le
  · exact ⟨sepIndex x hx le,(Ends.pairsIso _ _ h _ _).mpr (.inl (sepLeft x hx le).symm)⟩
  · have hr : x.flip.a+x.flip.c ≤ d-2 := (Nat.add_comm ..).trans_le hx
    exact ⟨sepIndex x.flip hr le,(Ends.pairsIso _ _ h _ _).mpr (.inr (sepLeft x.flip hr le).symm)⟩

def rooted (d : ℕ) : {x : Ends d // x.a+x.c ≤ d-2} ≃ Rows (d-2-1) 1 where
  toFun x :=
    have := x.val.left
    have := x.val.right
    have := x.property
    ⟨⟨x.val.a-1,by omega⟩,⟨x.val.c-1,show x.val.c-1 < d-2-1-1*(x.val.a-1+1)+1 by omega⟩⟩
  invFun i :=
    have := i.1.isLt
    have : i.2.val < d-2-1-1*(i.1.val+1)+1 := i.2.isLt
    ⟨⟨i.1.val+1,i.2.val+1,by omega,by omega,by omega⟩,
      show i.1.val+1+(i.2.val+1) ≤ d-2 by omega⟩
  left_inv x := Subtype.ext (Ends.ext _ _ (Nat.sub_add_cancel x.val.left) (Nat.sub_add_cancel x.val.right))
  right_inv i := rfl

def fixed (d : ℕ) : {x : Ends d // x.a+x.c ≤ d-2 ∧ x.flip = x} ≃ Fin ((d-2)/2) where
  toFun x :=
    have := x.val.left
    have := x.property.1
    have : x.val.c = x.val.a := congrArg Ends.a x.property.2
    ⟨x.val.a-1,by omega⟩
  invFun i :=
    have := i.isLt
    ⟨⟨i.val+1,i.val+1,by omega,by omega,by omega⟩,
      show i.val+1+(i.val+1) ≤ d-2 by omega,rfl⟩
  left_inv x := Subtype.ext (Ends.ext _ _ (Nat.sub_add_cancel x.val.left)
    ((Nat.sub_add_cancel x.val.left).trans (congrArg Ends.c x.property.2)))
  right_inv i := rfl

theorem reversalCount (d : ℕ) :
    Nat.card {x : Ends d // x.a+x.c ≤ d-2} = (d-2).choose 2 ∧
    Nat.card {x : Ends d // x.a+x.c ≤ d-2 ∧ x.flip = x} = (d-2)/2 ∧
    ((d-2).choose 2 + (d-2)/2)/2 = (d-2)^2/4 :=
  ⟨(Nat.card_congr (rooted d)).trans (labelled _),
    (Nat.card_congr (fixed d)).trans (Nat.card_fin _),halfSum _⟩

theorem dFour :
    Nat.card (Rows (4-2) 2) = 1 ∧ ((4-1)^2+2)/4 = (2 : ℕ) :=
  ⟨ordered _,rfl⟩

def pairEnd (d s : ℕ) (hs : s ≤ d) (i : Fin (s/2)) : Ends d :=
  have := i.isLt
  ⟨i.val+1,s-(i.val+1),by omega,by omega,by omega⟩

theorem pairProp (s : ℕ) (hs : s ≤ d) (i : Fin (s/2)) :
    (pairEnd d s hs i).a + (pairEnd d s hs i).c = s ∧
    (pairEnd d s hs i).a ≤ (pairEnd d s hs i).c :=
  have := i.isLt
  by simp only [pairEnd]; omega

theorem pairRep (s : ℕ) (hs : s ≤ d) (x : Ends d) (e : x.a+x.c = s)
    (h : x.a ≤ x.c) : ∃ i, x = pairEnd d s hs i :=
  have := x.left
  ⟨⟨x.a-1,by omega⟩,Ends.ext _ _ (by simp only [pairEnd]; omega) (by simp only [pairEnd]; omega)⟩

/-- s=d, d-1, d-2 respectively for one, two, three consecutive pairs. -/
theorem block (hd : 3 ≤ d) (s : ℕ) (hs : s ≤ d) (m : Bool) :
    Census (fun x : Ends d => x.a+x.c = s) (fun x => x.pairs true m)
      (pairEnd d s hs) (s/2) := by
  refine ⟨Nat.card_fin _,fun i => (pairProp s hs i).1,?_,?_⟩
  · intro x hx
    rcases le_total x.a x.c with h|h
    · obtain ⟨i,e⟩ := pairRep s hs x hx h
      exact ⟨i,(Ends.pairsIso _ _ hd _ _).mpr (.inl e)⟩
    · obtain ⟨i,e⟩ := pairRep s hs x.flip ((Nat.add_comm ..).trans hx) h
      exact ⟨i,(Ends.pairsIso _ _ hd _ _).mpr (.inr e)⟩
  · intro i j h
    have a := congrArg Ends.a (sorted _ _ (pairProp s hs i).2 (pairProp s hs j).2
      ((Ends.pairsIso _ _ hd _ _).mp h))
    exact Fin.ext (Nat.succ.inj a)

def abEnd (d : ℕ) (i : Fin (d-2)) : Ends d :=
  have := i.isLt
  ⟨i.val+1,d-2-i.val,by omega,by omega,by omega⟩

theorem oriented (hd : 3 ≤ d) :
    Census (fun x : Ends d => x.a+x.c = d-1) (fun x => x.mixed false false)
      (abEnd d) (d-2) := by
  have room (i : Fin (d-2)) : (abEnd d i).a + (abEnd d i).c = d-1 := by
    have := i.isLt; simp only [abEnd]; omega
  refine ⟨Nat.card_fin _,room,?_,?_⟩
  · intro x hx
    have := x.left
    have := x.right
    exact ⟨⟨x.a-1,by omega⟩,(Ends.mixedIso _ _ hd (by omega) _ _ _ _).mpr
      ⟨Ends.ext _ _ (by simp only [abEnd]; omega) (by simp only [abEnd]; omega),rfl,rfl⟩⟩
  · intro i j h
    have hx := room i
    have e := ((Ends.mixedIso _ _ hd (by omega) _ _ _ _).mp h).1
    exact Fin.ext (Nat.succ.inj (congrArg Ends.a e))

def short : Ends 3 := ⟨1,1,by decide,by decide,by decide⟩

/-- For d=3 and r=5 use a Boolean specifying the layer of the deletion. -/
theorem twoClasses :
    Census (fun _ : Bool => True) (fun b => short.mixed b (!b)) id 2 :=
  ⟨by simp,fun _ => trivial,fun b _ => ⟨b,⟨SimpleGraph.Iso.refl⟩⟩,
    fun _ _ h => ((short.mixedIso short (by decide) (by decide) _ _ _ _).mp h).2.1⟩

theorem oneClass :
    Census (fun _ : Unit => True) (fun _ => short.mixed true true) id 1 :=
  ⟨by simp,fun _ => trivial,fun b _ => ⟨b,⟨SimpleGraph.Iso.refl⟩⟩,
    fun _ _ _ => Subsingleton.elim ..⟩

def shortPair (b : Bool) : Band 3 where
  extra i := if i = 1 ∨ i = 2 then 1 else 0
  cut i := i = (if b then 1 else 2)
  left := rfl
  right := rfl
  room i h := by cases b <;> simp at h <;> simp [h]

theorem shortPairClass :
    Census (fun _ : Bool => True) shortPair (fun _ : Unit => false) 1 := by
  refine ⟨by simp,fun _ => trivial,?_,fun _ _ _ => Subsingleton.elim ..⟩
  intro b _
  cases b with
  | false => exact ⟨(),⟨SimpleGraph.Iso.refl⟩⟩
  | true =>
    refine ⟨(),⟨Band.transport _ _ (b := true) ?_⟩⟩
    intro i hi
    simp [shortPair,Band.turn]
    split_ifs <;> omega

theorem orientedFour :
    ¬ Nonempty (((abEnd 4 0).mixed false false).G ≃g ((abEnd 4 1).mixed false false).G) :=
  fun h => (show (1 : ℕ) ≠ 2 by decide)
    (congrArg Ends.a (((abEnd 4 0).mixedIso _ (by decide) (by decide) _ _ _ _).mp h).1)

end Orb
