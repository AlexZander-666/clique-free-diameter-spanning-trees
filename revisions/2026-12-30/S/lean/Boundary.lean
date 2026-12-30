import First

namespace Orb
open Count25 Count25.Layout Count25.Rule G32
variable {w r d : ℕ} {Z : Code w}

/-- Quantify the marks only on the k+1 active coordinates. -/
def Pattern (Z : Code w) (u : Rule.Lengths w) :=
  ∀ i ≤ Z.1.length, (flags Z.2 i = false ↔ vec u i = 0) ∧
    (flags Z.2 i = true ↔ ∃ x, vec u i = 1+x)

theorem patternIff (Z : Code w) (u : Rule.Lengths w) :
    Pattern Z u ↔ Signs Z.1 (flags Z.2) (vec u) := by
  constructor
  · intro h
    apply sign_of
    intro i hi
    rw [(h i hi).2]
    exact ⟨fun ⟨x,hx⟩ => by omega,fun t => ⟨vec u i - 1,by omega⟩⟩
  · intro s i hi
    have h := sign_get _ _ _ s i hi
    exact ⟨by cases e : flags Z.2 i <;> simp [e] at h ⊢ <;> omega,
      h.trans ⟨fun t => ⟨vec u i - 1,by omega⟩,fun ⟨x,hx⟩ => by omega⟩⟩

theorem gate (Z : Code w) (d r : ℕ) :
    Z ∈ pool w d r ↔ Template w r Z.1 ∧ Pattern Z (Rule.trial Z d) ∧
    Fits Z.1 (vec (Rule.trial Z d)) d := by
  rw [pool_iff,patternIff]
  exact ⟨fun ⟨c,h⟩ => ⟨c,(Rule.nonempty_iff c).mp h⟩,
    fun ⟨c,h⟩ => ⟨c,_,h⟩⟩

/-- Even before checking Template, the mask is false beyond slot w.
    The filled vector has zero there whenever the premise holds. -/
theorem revision (Z : Code w) (d : ℕ) :
    (∃ u, Pattern Z u ∧ Fits Z.1 (vec u) d) ↔
      Pattern Z (Rule.trial Z d) ∧ Fits Z.1 (vec (Rule.trial Z d)) d := by
  simp only [patternIff]
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨u,s,f⟩
  let v := fill Z.1 (flags Z.2) d
  have m : Signs Z.1 (flags Z.2) v ∧ Fits Z.1 v d :=
    (fixed_iff _ _ _).mp ⟨vec u,s,f⟩
  have eq (i) (hi : i ≤ Z.1.length) : v i = vec (Rule.trial Z d) i := by
    by_cases e : i < w+1
    · simp [vec,Rule.trial,restrict,v,e]
    · have h := sign_get _ _ _ m.1 i hi
      simp [flags,e] at h
      simp [vec,e,h]
  exact ⟨sign_of _ _ _ (fun i hi => (sign_get _ _ _ m.1 i hi).trans (by rw [eq i hi])),
    (fit_coords _ _ _ _ eq).mp m.2⟩

theorem shortage (h : d < span Z.1 (floorVec (flags Z.2))) :
    (¬ ∃ u, Member Z d u) ∧ Z ∉ pool w d r :=
  have no : ¬ ∃ u, Member Z d u := fun ⟨u,s,t⟩ =>
    (Nat.not_le_of_lt h) ((floor_le _ _ (vec u) s).trans_eq t.1)
  ⟨no,fun g => no (pool_iff.mp g).2⟩

theorem ignore {u v : Rule.Lengths w}
    (h : ∀ i ≤ Z.1.length, vec u i = vec v i) :
    (Member Z d u ↔ Member Z d v) ∧ Rule.expand Z u = Rule.expand Z v := by
  have eq : Pattern Z u ↔ Pattern Z v := forall_congr' fun i =>
    forall_congr' fun hi => by rw [h i hi]
  rw [patternIff,patternIff] at eq
  exact ⟨and_congr eq (fit_coords _ _ _ _ h),(relevant _ _ _ h).1⟩

/-- Dropping the prescribed pattern from the existential is unsound, even
    for a genuine template: the rejected trial passes Fits itself. -/
theorem fitOnly :
    ∃ P : Net, Template 1 4 [P] ∧ Classify.one P ∧ P.ht = 2 ∧
      let U : Code 1 := ([P],fun _ => false)
      let t := Rule.trial U 3
      vec t 0 = 0 ∧ vec t 1 = 1 ∧ Fits U.1 (vec t) 3 ∧
      ¬ Pattern U t ∧ U ∉ pool 1 3 4 := by
  obtain ⟨P,c,b,e,g,j,n,no⟩ := G32.boundary
  let U : Code 1 := ([P],fun _ => false)
  let t := Rule.trial U 3
  have a : vec t 0 = 0 := g
  have z : vec t 1 = 1 := j
  have s := Classify.std_one b
  refine ⟨P,c,b,e,g,j,?_,fun p => n ((patternIff _ _).mp p),fun p => no (pool_iff.mp p).2⟩
  refine ⟨?_,⟨.inl s.closed,trivial⟩,⟨?_,?_⟩,trivial⟩
  · change vec t 0 + (P.ht + vec t 1) = 3
    rw [a,z,e]
  · exact fun x y => (s.small x y).trans (by decide)
  · intro x
    exact (s.small x P.z).trans (by rw [e]; omega)

/-- Conversely, two height-two pieces have the requested all-zero
    pattern after truncated subtraction, despite being too tall. -/
theorem signsOnly :
    ∃ P : Net, Template 2 4 [P,P] ∧ Classify.one P ∧ P.ht = 2 ∧
      let U : Code 2 := ([P,P],fun _ => false)
      let t := Rule.trial U 3
      Pattern U t ∧ ¬ Fits U.1 (vec t) 3 ∧ U ∉ pool 2 3 4 := by
  obtain ⟨P,c,b,e,_⟩ := G32.boundary
  let U : Code 2 := ([P,P],fun _ => false)
  let t := Rule.trial U 3
  have s := Classify.std_one b
  have c' : Template 2 4 [P,P] :=
    ⟨⟨c.1.1,c.1.2.1,c.1⟩,fun A h => c.2.1 A (by simpa using h),
      by simp [mass,s.cost],s.free,c.2.2.2⟩
  have h : 3 < span U.1 (floorVec (flags U.2)) := by
    change 3 < 0+(P.ht+(0+(P.ht+0)))
    rw [e]; decide
  have pat : Pattern U t := by
    apply (patternIff U t).mpr
    change ((false = true ↔ 0 < 0) ∧ (false = true ↔ 0 < 0) ∧
      (false = true ↔ 0 < 3-P.ht-P.ht))
    rw [e]; decide
  exact ⟨P,c',b,e,pat,fun fit => (shortage (Z := U) (r := 4) h).1
    ⟨t,(patternIff _ _).mp pat,fit⟩,(shortage (Z := U) h).2⟩

/-- Empty layout (w=0). Even here the unique slot is active. -/
theorem emptyCase (d r : ℕ) (m : Mask 0) :
    (([],m) : Code 0) ∈ pool 0 d r ↔ (m 0 = true ↔ 0 < d) :=
  have c : Template 0 r [] := ⟨trivial,fun _ h => (List.not_mem_nil h).elim,rfl,trivial⟩
  have f : Fits [] (vec (Rule.trial (([],m) : Code 0) d)) d := ⟨rfl,trivial,trivial⟩
  (gate ([],m) d r).trans
    ⟨fun h => (patternIff _ _).mp h.2.1,fun h => ⟨c,(patternIff _ _).mpr h,f⟩⟩

/-- The zero additions case and the empty-mark case use the same base check. -/
theorem exactSpan (c : Template w r Z.1) (h : span Z.1 (floorVec (flags Z.2)) = d) :
    Z ∈ pool w d r ↔ Fits Z.1 (floorVec (flags Z.2)) d := by
  rw [pool_iff]
  refine ⟨?_,fun f => ⟨c,_,truncate (len c) (floor_sign _ _) f⟩⟩
  rintro ⟨_,u,m⟩
  obtain ⟨s,t,perm,rows⟩ := m
  exact ⟨h,floor_permit _ _ _ s perm,
    floor_rows _ _ _ _ _ _ s rows (by omega)⟩

end Orb
