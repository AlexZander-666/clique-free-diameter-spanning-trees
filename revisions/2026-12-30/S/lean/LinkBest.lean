import LinkCover
open G32Address G32.Cost Count25 Count25.Layout Count25.Rule Steps32 SimpleGraph
namespace Link32
noncomputable section
variable {w d r : ℕ} {a b : Address w} {Y : Code w}

def passed (b : Address w) (d r : ℕ) := (one b d r).val.z.result.isSome = true

theorem passed_iff (b : Address w) (d r : ℕ) :
    passed b d r ↔ ValidBoard b ∧ (network b).CliqueFree r ∧
    ∃ x, Steps32.Family (tailOf b).length d (layers b) (marks (indices b)) (network b) x := by
  unfold passed
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨S,t⟩,h⟩
    obtain ⟨a,g,e,_⟩ := (run_ok (tailOf b) b.2 d r (limits b).1 S t).mp h
    exact ⟨a,g,e⟩
  · rintro ⟨a,g,e⟩
    exact ⟨_,(run_ok (tailOf b) b.2 d r (limits b).1 _ _).mpr ⟨a,g,e,rfl,rfl⟩⟩

theorem accepted_iff (p : Paired a b) (d : ℕ) (hr : 4 ≤ r) :
    passed b d r ↔ ∃ Y, G32Address.decode a = some Y ∧ Y ∈ pool w d r := by
  rw [passed_iff]
  rcases relate p with ⟨e,h⟩|⟨Y,e,h,⟨u⟩⟩
  · simp only [e,h,false_and,reduceCtorEq,exists_const]
  rw [and_iff_right h,filter_eq u d hr,e]
  simp

theorem key_score (m : passed b d r) :
    key (one b d r).val = (tau (network b) : ℚ) := by
  obtain ⟨⟨S,t⟩,e⟩ := Option.isSome_iff_exists.mp m
  have q := ((run_ok (tailOf b) b.2 d r (limits b).1 S t).mp e).2.2.2.2
  unfold key
  rw [e]
  exact q

theorem code_score (p : Paired a b) (e : G32Address.decode a = some Y)
    (m : passed b d r) : key (one b d r).val = (weight Y.1 : ℚ) := by
  rcases relate p with ⟨t,_⟩|⟨Z,t,_,⟨u⟩⟩
  · rw [e] at t; contradiction
  obtain rfl := Option.some.inj (t.symm.trans e)
  rw [key_score m,score_eq u]

theorem scheduled {a : Address w} : a ∈ schedule w ↔ a ∈ inputs w := by
  rw [← List.mem_toFinset,(schedule_once w).2]

theorem computed_best (w : ℕ) (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (scan w d r).val.1 = (best w d r : ℚ) := by
  rw [← maximum_eq _ hd]
  apply le_antisymm
  · apply (best_le ..).mpr
    refine ⟨by positivity,?_⟩
    intro b u
    by_cases m : passed b d r
    · obtain ⟨a,v,p⟩ := pair_left u
      obtain ⟨Y,e,t⟩ := (accepted_iff p d hr).mp m
      have n := accepts.mpr ⟨scheduled.mp v,Y,e,t⟩
      have q := Finset.le_sup (f := value) n
      rw [score e] at q
      rw [code_score p e m]
      exact_mod_cast q
    · have g : (one b d r).val.z.result = none := by
        unfold passed at m
        cases h : (one b d r).val.z.result
        · rfl
        · rw [h] at m; contradiction
      simp [key,g]
  · obtain ⟨z,f⟩ := (best_le w d r _).mp le_rfl
    have t : ∀ a ∈ accepted w d r, (value a : ℚ) ≤ (scan w d r).val.1 := by
      intro a h
      obtain ⟨u,Y,e,m⟩ := accepts.mp h
      obtain ⟨b,v,p⟩ := pair_right (scheduled.mpr u)
      have n := (accepted_iff p d hr).mpr ⟨Y,e,m⟩
      rw [score e,← code_score p e n]
      exact f b v
    by_cases h : (accepted w d r).Nonempty
    · obtain ⟨a,u,e⟩ := Finset.exists_mem_eq_sup _ h value
      unfold maximum; rw [e]; exact t a u
    · rw [maximum,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty]
      simpa using z

theorem winner_iff (p : Paired a b) (u : a ∈ schedule w) (v : b ∈ schedule w)
    (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (one b d r).val ∈ (scan w d r).val.2 ↔ a ∈ winners w d r := by
  rw [ties,G32Address.winners,Finset.mem_filter,accepts]
  constructor
  · rintro ⟨_,_,m,e⟩
    obtain ⟨Y,f,t⟩ := (accepted_iff p d hr).mp m
    rw [code_score p f m,computed_best _ hd hr] at e
    refine ⟨⟨scheduled.mp u,Y,f,t⟩,?_⟩
    rw [score f,maximum_eq w hd r]
    exact_mod_cast e
  · rintro ⟨⟨_,Y,f,t⟩,e⟩
    have m := (accepted_iff p d hr).mpr ⟨Y,f,t⟩
    refine ⟨v,rfl,m,?_⟩
    rw [code_score p f m,computed_best _ hd hr]
    rw [score f,maximum_eq w hd r] at e
    exact_mod_cast e
end
end Link32
