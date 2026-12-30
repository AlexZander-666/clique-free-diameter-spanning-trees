import G32Transfer
open Count25 Count25.Layout Count25.Rule SimpleGraph G32.Cost
namespace G32Address
noncomputable section
open scoped Classical
variable {w d r : ℕ} {a : Address w} {Y Z : Code w}

/-- Finite mathematical scan. The test is the original single-trial predicate.
    Keep address identities even when the decoded codes coincide. -/
def accepted (w d r : ℕ) := (inputs w).filter fun a =>
  ∃ Y, decode a = some Y ∧ Eligible w d r Y

def value (a : Address w) := ((decode a).map fun Y => weight Y.1).getD 0
def maximum (w d r : ℕ) := (accepted w d r).sup value
def winners (w d r : ℕ) := (accepted w d r).filter (fun a => value a = maximum w d r)

theorem visits (w : ℕ) :
    (inputs w).toList.Nodup ∧
    (∀ a, a ∈ (inputs w).toList ↔ w = 0 → a = pathAddr w) ∧
    (inputs w).toList.length = if w = 0 then 1 else 6 * 4^(w-1) * 2^edgeCap w := by
  refine ⟨Finset.nodup_toList _,?_,?_⟩
  · intro a; by_cases z : w = 0 <;> simp [inputs,z]
  · by_cases z : w = 0
    · simp [inputs,z]
    · simp only [inputs,z,if_false,Finset.length_toList,Finset.card_univ,capacity]

theorem accepts : a ∈ accepted w d r ↔
    a ∈ inputs w ∧ ∃ Y, decode a = some Y ∧ Y ∈ pool w d r := by
  simp only [accepted,Finset.mem_filter,pool,Set.Finite.mem_toFinset]
  rfl

theorem score (h : decode a = some Y) : value a = weight Y.1 := by simp [value,h]

theorem source (h : a ∈ accepted w d r) (e : decode a = some Y) : Y ∈ pool w d r := by
  obtain ⟨_,Z,u,m⟩ := accepts.mp h
  exact Option.some.inj (u.symm.trans e) ▸ m

theorem maximum_eq (w : ℕ) (hd : 3 ≤ d) (r : ℕ) :
    maximum w d r = best w d r := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a h
    obtain ⟨_,Y,e,m⟩ := accepts.mp h
    exact (score e).trans_le (Finset.le_sup (f := fun Z : Code w => weight Z.1) m)
  · apply Finset.sup_le
    intro Z z
    obtain ⟨a,b,Y,e,m,t⟩ := cover hd z
    have h : a ∈ accepted w d r := accepts.mpr ⟨b,Y,e,m⟩
    exact ((same_score t.1).symm.trans (score e).symm).trans_le (Finset.le_sup (f := value) h)

theorem from_winner (hd : 3 ≤ d) (a : Address w) (h : a ∈ winners w d r) :
    ∃ Y, decode a = some Y ∧ Y ∈ answers w d r := by
  obtain ⟨b,u⟩ := Finset.mem_filter.mp h
  obtain ⟨_,Y,e,m⟩ := accepts.mp b
  exact ⟨Y,e,Finset.mem_filter.mpr
    ⟨m,(score e).symm.trans (u.trans (maximum_eq _ hd _))⟩⟩

theorem all_ties (hd : 3 ≤ d) (m : Z ∈ answers w d r) :
    ∃ a ∈ winners w d r, ∃ Y, decode a = some Y ∧ Equivalent Y Z ∧
      ∀ d' u, (Member Y d' u ↔ Member Z d' u) ∧ (expand Y u).Same (expand Z u) := by
  obtain ⟨z,h⟩ := Finset.mem_filter.mp m
  obtain ⟨a,b,Y,e,p,t⟩ := cover hd z
  exact ⟨a,Finset.mem_filter.mpr ⟨accepts.mpr ⟨b,Y,e,p⟩,
    (score e).trans ((same_score t.1).trans (h.trans (maximum_eq _ hd _).symm))⟩,
    Y,e,t,all_vectors t⟩

theorem complete_scan (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r)
    {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = maximum w d r ↔
      ∃ a ∈ winners w d r, ∃ Y, decode a = some Y ∧
        ∃ u, Member Y d u ∧ Nonempty ((expand Y u).G ≃g G) := by
  rw [maximum_eq w hd r,Rule.exact hd hr]
  constructor
  · rintro ⟨Z,m,u,h,⟨e⟩⟩
    obtain ⟨a,b,Y,t,_,v⟩ := all_ties hd m
    obtain ⟨f,_,_⟩ := (v d u).2
    exact ⟨a,b,Y,t,u,(v d u).1.mpr h,⟨f.trans e⟩⟩
  · rintro ⟨a,b,Y,t,u,h,e⟩
    obtain ⟨X,x,y⟩ := from_winner hd _ b
    obtain rfl := Option.some.inj (t.symm.trans x)
    exact ⟨_,y,u,h,e⟩
end
end G32Address
