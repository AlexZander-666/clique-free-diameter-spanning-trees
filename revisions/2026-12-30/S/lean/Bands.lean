import Count25.Metric

namespace Orb
open SimpleGraph Count25

/-- Number of extra vertices per level, with the missing edge
    canonically placed on ranks zero and one when present. -/
structure Band (d : ℕ) where
  extra : ℕ → ℕ
  cut : ℕ → Prop
  left : extra 0 = 0
  right : extra d = 0
  room : ∀ i, cut i → 0 < extra i

namespace Band
variable {d : ℕ} (P Q : Band d)
abbrev V := {x : ℕ × ℕ // x.1 ≤ d ∧ x.2 ≤ P.extra x.1}
def atRank (i : ℕ) (hi : i ≤ d) : P.V := ⟨(i,0),hi,Nat.zero_le _⟩

def G : SimpleGraph P.V where
  Adj x y := x.val.1 + 1 = y.val.1 ∨ y.val.1 + 1 = x.val.1 ∨
    (x.val.1 = y.val.1 ∧ x.val.2 ≠ y.val.2 ∧
      ¬ (P.cut x.val.1 ∧ x.val.2 + y.val.2 = 1))
  symm := by
    constructor
    rintro x y (h|h|⟨e,n,m⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨e.symm,Ne.symm n,by rwa [← e,Nat.add_comm]⟩)
  loopless := ⟨fun x h => by rcases h with h|h|h <;> omega⟩

theorem layers : Layered P.G (P.atRank 0 (Nat.zero_le _)) (fun x => x.val.1) :=
  ⟨rfl,fun x e => Subtype.ext (Prod.ext e.symm
    (Nat.eq_zero_of_le_zero (x.property.2.trans_eq ((congrArg P.extra e).trans P.left))).symm),
    fun _ _ h => by change _ ∨ _ ∨ _ at h; rcases h with h|h|h <;> omega,
    fun x hx => ⟨P.atRank (x.val.1-1) ((Nat.sub_le _ _).trans x.property.1),
      .inl (Nat.sub_add_cancel hx), Nat.sub_add_cancel hx⟩⟩

theorem climb (x y : P.V) (lt : x.val.1 < y.val.1) :
    P.G.dist x y ≤ y.val.1 - x.val.1 :=
  if h : x.val.1 + 1 = y.val.1 then
    (dist_eq_one_iff_adj.mpr (show P.G.Adj x y from .inl h)).le.trans (by omega)
  else
    let z := P.atRank (x.val.1+1) (lt.trans_le y.property.1)
    have e : z.val.1 = x.val.1+1 := rfl
    have step : P.G.dist x z = 1 := dist_eq_one_iff_adj.mpr (.inl rfl)
    have rest := climb z y (by omega)
    (P.layers.connected.dist_triangle (v := z)).trans (by omega)
termination_by y.val.1 - x.val.1
decreasing_by change y.val.1 - (x.val.1+1) < y.val.1 - x.val.1; omega

theorem gap (x y : P.V) (lt : x.val.1 < y.val.1) :
    P.G.dist x y = y.val.1 - x.val.1 :=
  le_antisymm (P.climb x y lt) (Nat.sub_le_iff_le_add'.mpr
    (metric_band P.layers.connected _ P.layers.band x y))

theorem near (hd : 3 ≤ d) (x y : P.V) (e : x.val.1 = y.val.1) :
    P.G.dist x y ≤ 2 :=
  let i := if x.val.1 = 0 then 1 else x.val.1-1
  have h : i ≤ d := by have := x.property.1; unfold i; split <;> omega
  let z := P.atRank i h
  have hz : z.val.1 = i := rfl
  have ex : P.G.Adj x z := by
    change _ ∨ _ ∨ _
    unfold i at hz
    split at hz <;> omega
  have ey : P.G.Adj z y := by
    change _ ∨ _ ∨ _
    unfold i at hz
    split at hz <;> omega
  (P.layers.connected.dist_triangle (v := z)).trans
    (Nat.add_le_add (dist_eq_one_iff_adj.mpr ex).le (dist_eq_one_iff_adj.mpr ey).le)

theorem ends (hd : 3 ≤ d) (x y : P.V) (h : P.G.dist x y = d) :
    x.val.1 = 0 ∧ y.val.1 = d ∨ x.val.1 = d ∧ y.val.1 = 0 :=
  have := x.property.1
  have := y.property.1
  (lt_trichotomy x.val.1 y.val.1).elim
    (fun t => by have := P.gap x y t; omega)
    (Or.rec (fun t => by have := P.near hd x y t; omega)
      (fun t => by have := P.gap y x t; rw [dist_comm] at h; omega))

theorem back (x y : P.V) (h : x.val.1 = d) :
    P.G.dist x y = d-y.val.1 :=
  if t : y.val.1 < x.val.1 then
    dist_comm.trans ((P.gap y x t).trans (congrArg (·-y.val.1) h))
  else
    have e : y.val.1 = d := by have := y.property.1; omega
    have same : x = y := Subtype.ext (Prod.ext (h.trans e.symm)
      (by have a := x.property.2; have b := y.property.2; rw [h,P.right] at a; rw [e,P.right] at b; omega))
    (P.layers.connected.dist_eq_zero_iff.mpr same).trans (by omega)

theorem orient (hd : 3 ≤ d) (e : P.G ≃g Q.G) :
    (∀ x : P.V, (e x).val.1 = x.val.1) ∨
    (∀ x : P.V, (e x).val.1 = d - x.val.1) :=
  let o := P.atRank 0 (Nat.zero_le _)
  let z := P.atRank d le_rfl
  have same : ∀ x, Q.G.dist (e o) (e x) = x.val.1 := fun x =>
    (metric_iso e P.layers.connected _ _).trans (P.layers.dist x)
  (Q.ends hd _ _ (show Q.G.dist (e o) (e z) = d from same z)).elim
    (fun a =>
      have eq := Q.layers.unique (e o) a.1
      Or.inl fun x => (Q.layers.dist (e x)).symm.trans
        ((congrArg (fun v => Q.G.dist v (e x)) eq).trans (same x)))
    (fun a => Or.inr fun x =>
      have t := Q.back (e o) (e x) a.1
      have h := same x
      have := (e x).property.1
      by omega)

def fibre (i : ℕ) (hi : i ≤ d) :
    {x : P.V // x.val.1 = i} ≃ Fin (P.extra i + 1) where
  toFun x := ⟨x.val.val.2, Nat.lt_succ_of_le (x.val.property.2.trans_eq (congrArg P.extra x.property))⟩
  invFun j := ⟨⟨(i,j.val),hi,Nat.le_of_lt_succ j.isLt⟩,rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

def Align (e : P.G ≃g Q.G) (i j : ℕ) := ∀ x, x.val.1 = i ↔ (e x).val.1 = j

theorem missing (e : P.G ≃g Q.G) {i j : ℕ} (hi : i ≤ d) (a : P.Align Q e i j)
    (h : P.cut i) : Q.cut j :=
  let x := P.atRank i hi
  let y : P.V := ⟨(i,1),hi,P.room i h⟩
  have n : x ≠ y := fun eq => Nat.zero_ne_one (congrArg (fun v : P.V => v.val.2) eq)
  have na : ¬ P.G.Adj x y := by simp [G,x,y,atRank,h]
  have ex := (a x).mp rfl
  have ey := (a y).mp rfl
  have ne : (e x).val.2 ≠ (e y).val.2 := fun t =>
    n (e.injective (Subtype.ext (Prod.ext (ex.trans ey.symm) t)))
  Classical.byContradiction fun no => na (e.map_adj_iff.mp
    (.inr (.inr ⟨ex.trans ey.symm,ne,fun z => no (ex ▸ z.1)⟩)))

theorem invariant (e : P.G ≃g Q.G) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (a : P.Align Q e i j) :
    P.extra i = Q.extra j ∧ (P.cut i ↔ Q.cut j) :=
  have rev : Q.Align P e.symm j i := fun y =>
    ((a (e.symm y)).trans (by rw [e.apply_symm_apply])).symm
  let f := (P.fibre i hi).symm.trans ((Equiv.subtypeEquiv (p := fun x : P.V => x.val.1 = i) (q := fun y : Q.V => y.val.1 = j) e.toEquiv a).trans (Q.fibre j hj))
  ⟨Nat.succ.inj (((Nat.card_fin _).symm.trans (Nat.card_congr f)).trans (Nat.card_fin _)),
    P.missing Q e hi a,Q.missing P e.symm hj rev⟩

def turn (b : Bool) (d i : ℕ) := if b then d-i else i

theorem bounded (b : Bool) {i : ℕ} (h : i ≤ d) : turn b d i ≤ d := by
  unfold turn
  split <;> omega

theorem twice (b : Bool) {i : ℕ} (h : i ≤ d) : turn b d (turn b d i) = i := by
  cases b <;> simp [turn]; omega

def Match (b : Bool) := ∀ i ≤ d, P.extra i = Q.extra (turn b d i) ∧
    (P.cut i ↔ Q.cut (turn b d i))

theorem mirror {b : Bool} (h : P.Match Q b) : Q.Match P b :=
  fun i hi =>
    have a := h _ (bounded b hi)
    by rw [twice b hi] at a; exact ⟨a.1.symm,a.2.symm⟩

def move {b : Bool} (h : P.Match Q b) (x : P.V) : Q.V :=
  ⟨(turn b d x.val.1,x.val.2),bounded b x.property.1,x.property.2.trans_eq (h _ x.property.1).1⟩

def transport {b : Bool} (h : P.Match Q b) : P.G ≃g Q.G where
  toFun := P.move Q h
  invFun := Q.move P (P.mirror Q h)
  left_inv x := Subtype.ext (Prod.ext (twice b x.property.1) rfl)
  right_inv x := Subtype.ext (Prod.ext (twice b x.property.1) rfl)
  map_rel_iff' := by
    intro x y
    have hx := x.property.1
    have hy := y.property.1
    change Q.G.Adj (P.move Q h x) (P.move Q h y) ↔ P.G.Adj x y
    simp only [G,move,← (h _ hx).2]
    cases b <;> simp only [turn,if_true,Bool.false_eq_true,if_false]
    by_cases hc : P.cut x.val.1 <;> simp [hc] <;> omega

theorem iso (hd : 3 ≤ d) :
    Nonempty (P.G ≃g Q.G) ↔ P.Match Q false ∨ P.Match Q true :=
  ⟨fun ⟨e⟩ => (P.orient Q hd e).elim
    (fun same => Or.inl fun i hi => P.invariant Q e hi (bounded false hi)
      (fun x => by rw [same]; rfl))
    (fun rev => Or.inr fun i hi => P.invariant Q e hi (bounded true hi)
      (fun x => by rw [rev]; have := x.property.1; simp only [turn,if_true]; omega)),
    fun h => h.elim (fun a => ⟨P.transport Q a⟩) (fun a => ⟨P.transport Q a⟩)⟩

end Band
end Orb
