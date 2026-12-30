import CensusB
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {w d r t : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)

theorem allLabels {A : Type} {ok : A → Prop} {family : A → Band d}
    (m : Matches w d r t ok family) :
    Admissible w d r G ∧ tau G = t ↔ InFamily ok family G := by
  rw [exactly m G]
  constructor
  · rintro ⟨x,h,⟨e⟩⟩
    exact ⟨x,h,false,(family x).natural,⟨e.trans (family x).natural.standard.symm⟩⟩
  · rintro ⟨x,h,b,L,⟨e⟩⟩
    exact ⟨x,h,⟨(e.trans L.standard).trans ((family x).orientIso b)⟩⟩

omit [Finite V] in
def cases3 (d r : ℕ) :=
  if r = 4 then
    if d = 3 then InFamily (fun _ : Unit => True) (fun _ => short.mixed true true) G
    else InFamily (fun y : Ends d => y.a+y.c = d-2) (fun y => y.pairs true true) G
  else if r = 5 then
    if d = 3 then InFamily (fun _ : Bool => True) (fun b => short.mixed b (!b)) G
    else InFamily (fun y : Ends d => y.a+y.c = d-2) (fun y => y.pairs true false) G
  else InFamily (fun y : Ends d => y.a+y.c = d-1) (fun y => y.mixed false false) G

theorem rowCases (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Admissible 3 d r G ∧ tau G = (Explicit.row d r).value ↔ cases3 G d r := by
  rcases eq_or_lt_of_le hr with e|h
  · subst r
    rcases eq_or_lt_of_le hd with u|u
    · subst d; exact allLabels G k4small
    · simpa [Explicit.row,cases3,Ne.symm u.ne] using allLabels G (k4long u)
  · rcases eq_or_lt_of_le (show 5 ≤ r by omega) with e|k
    · subst r
      rcases eq_or_lt_of_le hd with u|u
      · subst d; exact allLabels G k5small
      · simpa [Explicit.row,cases3,Ne.symm u.ne] using allLabels G (k5long u)
    · simpa [Explicit.row,cases3,Ne.symm h.ne,Ne.symm k.ne] using allLabels G (freeMix hd k)

theorem toLayers (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (∃ (P : Net) (x : Vec), (Explicit.row d r).wins P ∧
      (Explicit.row d r).height + (x 0 + x 1) = d ∧ Nonempty ((build [P] x).G ≃g G)) ↔
      cases3 G d r := (Explicit.equality hd hr G).symm.trans (rowCases G hd hr)

theorem toSolo (hd : 3 ≤ d) (hr : 4 ≤ r) :
    (∃ L x, Solo (Explicit.row d r).wins L ∧ Budget L (Explicit.row d r).height d x ∧
      Nonempty ((build L x).G ≃g G)) ↔ cases3 G d r :=
  ((Explicit.all_three hd hr).exact G).symm.trans (rowCases G hd hr)

theorem uniqueEnds (hd : 3 ≤ d) (hr : 4 ≤ r) (a : Admissible 3 d r G)
    (t : tau G = (Explicit.row d r).value) :
    ∀ u v x y, G.dist u v = d → G.dist x y = d → s(u,v) = s(x,y) := by
  have lift {A : Type} {ok : A → Prop} {family : A → Band d}
      (m : Matches 3 d r (Explicit.row d r).value ok family) :
      ∃ B : Band d, Nonempty (G ≃g B.G) :=
    let ⟨x,_,e⟩ := (exactly m G).mp ⟨a,t⟩
    ⟨family x,e⟩
  have repr : ∃ B : Band d, Nonempty (G ≃g B.G) := by
    rcases eq_or_lt_of_le hr with e|h
    · subst r
      rcases eq_or_lt_of_le hd with u|u
      · subst d; exact lift k4small
      · exact lift (ok := fun y : Ends d => y.a+y.c = d-2) (family := fun y => y.pairs true true)
          (by simpa [Explicit.row,Ne.symm u.ne] using k4long u)
    · rcases eq_or_lt_of_le (show 5 ≤ r by omega) with e|k
      · subst r
        rcases eq_or_lt_of_le hd with u|u
        · subst d; exact lift k5small
        · exact lift (ok := fun y : Ends d => y.a+y.c = d-2) (family := fun y => y.pairs true false)
            (by simpa [Explicit.row,Ne.symm u.ne] using k5long u)
      · exact lift (ok := fun y : Ends d => y.a+y.c = d-1) (family := fun y => y.mixed false false)
          (by simpa [Explicit.row,Ne.symm h.ne,Ne.symm k.ne] using freeMix hd k)
  obtain ⟨B,⟨e⟩⟩ := repr
  have atL (u v : V) (h : (e u).val.1 = 0) (k : (e v).val.1 = 0) :=
    e.injective (uniqueAt h k B.left)
  have atR (u v : V) (h : (e u).val.1 = d) (k : (e v).val.1 = d) :=
    e.injective (uniqueAt h k B.right)
  have loc (x y : V) (h : G.dist x y = d) :=
    B.ends hd (e x) (e y) ((metric_iso e a.2.2.2.1 x y).trans h)
  intro u v x y b c
  rw [Sym2.eq_iff]
  rcases loc u v b with ⟨i,j⟩|⟨i,j⟩ <;> rcases loc x y c with ⟨k,l⟩|⟨k,l⟩
  · exact .inl ⟨atL _ _ i k,atR _ _ j l⟩
  · exact .inr ⟨atL _ _ i l,atR _ _ j k⟩
  · exact .inr ⟨atR _ _ i l,atL _ _ j k⟩
  · exact .inl ⟨atR _ _ i k,atL _ _ j l⟩
end Bridge
