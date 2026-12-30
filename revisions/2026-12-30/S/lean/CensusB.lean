import Mixed
import Separated
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.Layout Orb
variable {w d r t : ℕ}

theorem exactly {A : Type} {ok : A → Prop} {family : A → Band d}
    (m : Matches w d r t ok family) {V : Type} [Finite V] (G : SimpleGraph V) :
    Admissible w d r G ∧ tau G = t ↔ ∃ a, ok a ∧ Nonempty (G ≃g (family a).G) := by
  constructor
  · intro p
    have h : actual w d r t (cls G) := ⟨V,inferInstance,G,p.1,p.2,rfl⟩
    rw [m] at h
    obtain ⟨a,ha,e⟩ := h
    exact ⟨a,ha,(congrFun (congrFun e V) G).mpr ⟨Iso.refl⟩⟩
  · rintro ⟨a,ha,⟨k⟩⟩
    have h : actual w d r t (cls G) := by rw [m]; exact ⟨a,ha,eqClass k⟩
    obtain ⟨U,fin,H,p,q,e⟩ := h
    obtain ⟨i⟩ : Nonempty (G ≃g H) := (congrFun (congrFun e V) G).mpr ⟨Iso.refl⟩
    exact ⟨iso_admissible i.symm p,(tau_iso i).trans q⟩

noncomputable def number (w d r t : ℕ) := Nat.card (Subtype (actual w d r t))

theorem throughTwo (hd : 3 ≤ d) (hr : 4 ≤ r) :
    number 0 d r 1 = 1 ∧ number 1 d r 8 = d/2 ∧ number 2 3 4 60 = 1 ∧
    (4 ≤ d → number 2 d 4 64 = (d-2)^2/4) ∧
    (5 ≤ r → number 2 d r 100 = (d-1)/2) :=
  let ⟨a,b,c,k⟩ := Orb.throughTwo hd
  ⟨count (path hd hr) (pathCount d),count (blockA hd hr) a,count blockShort b,
   fun e => count (double e) (k e), fun e => count (blockAA hd e) c⟩

theorem three (hd : 3 ≤ d) :
    number 3 3 4 576 = 1 ∧ number 3 3 5 864 = 2 ∧
    (4 ≤ d → number 3 d 4 800 = (d-2)/2 ∧ number 3 d 5 1200 = (d-2)/2) ∧
    (6 ≤ r → number 3 d r 1296 = d-2) :=
  let ⟨a,b,c,k⟩ := Orb.three hd
  ⟨count k4small a,count k5small b,
   fun e => ⟨count (k4long e) (c e true),count (k5long e) (c e false)⟩,
   fun e => count (freeMix hd e) k⟩

def answer (d r : ℕ) :=
  if r = 4 then (if d = 3 then 1 else (d-2)/2)
  else if r = 5 then (if d = 3 then 2 else (d-2)/2) else d-2

theorem explicitRows (hd : 3 ≤ d) (hr : 4 ≤ r) :
    Explicit.Claim d r ∧ number 3 d r (Explicit.row d r).value = answer d r := by
  refine ⟨Explicit.all_three hd hr,?_⟩
  obtain ⟨a,b,c,k⟩ := three (r := r) hd
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    rcases eq_or_lt_of_le hd with e|e
    · subst d; exact a
    · simpa [Explicit.row,answer,Ne.symm e.ne] using (c e).1
  · rcases eq_or_lt_of_le (show 5 ≤ r by omega) with q|q
    · subst r
      rcases eq_or_lt_of_le hd with e|e
      · subst d; exact b
      · simpa [Explicit.row,answer,Ne.symm e.ne] using (c e).2
    · simpa [Explicit.row,answer,Ne.symm h.ne,Ne.symm q.ne] using k q
end Bridge
