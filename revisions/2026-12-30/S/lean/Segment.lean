import Orbit
import Count25.Explicit

namespace Bridge
open SimpleGraph Count25 Count25.Net Count25.Layout Orb
variable {d s m t : ℕ} {B : Band d} {P Q : Net}

def Flat (B : Band d) (s t : ℕ) :=
  ∀ i, s ≤ i → i ≤ t → B.extra i = 0

theorem uniqueAt {x y : B.V} (a : x.val.1 = m) (b : y.val.1 = m)
    (z : B.extra m = 0) : x = y :=
  Subtype.ext (Prod.ext (a.trans b.symm) (by
    have h := x.property.2
    have k := y.property.2
    rw [a,z] at h
    rw [b,z] at k
    omega))

structure Part (B : Band d) (P : Net) (s t : ℕ) where
  f : P.V → B.V
  inj : Function.Injective f
  src : (f P.o).val.1 = s
  tgt : (f P.z).val.1 = t
  bounds : ∀ u, s ≤ (f u).val.1 ∧ (f u).val.1 ≤ t
  onto : ∀ v : B.V, s ≤ v.val.1 → v.val.1 ≤ t → ∃ u, f u = v
  adj : ∀ u v, B.G.Adj (f u) (f v) ↔ P.G.Adj u v

theorem join (a : Nonempty (Part B P s m)) (b : Nonempty (Part B Q m t))
    (z : B.extra m = 0) : Nonempty (Part B (P.join Q) s t) := by
  obtain ⟨A⟩ := a
  obtain ⟨C⟩ := b
  let g := P.glue Q
  let f : (P.join Q).V → B.V := Sum.elim A.f fun v => C.f v.val
  have i (u : P.V) : f (g.i u) = A.f u := rfl
  have j (v : Q.V) : f (g.j v) = C.f v := by
    by_cases h : v = Q.o
    · subst v
      exact (congrArg f g.meet.symm).trans (uniqueAt A.tgt C.src z)
    · exact congrArg f (Glue.inj_ne P.z h)
  have cross (u : P.V) (v : Q.V) (e : f (g.i u) = f (g.j v)) : g.i u = g.j v := by
    rw [i,j] at e
    have k := (A.bounds u).2
    rw [e] at k
    have y := le_antisymm k (C.bounds v).1
    rw [A.inj (uniqueAt ((congrArg (fun x : B.V => x.val.1) e).trans y) A.tgt z),
        C.inj (uniqueAt y C.src z)]
    exact g.meet
  have inj : Function.Injective f := by
    intro x y
    rcases g.cover x with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases g.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact fun e => congrArg g.i (A.inj e)
    · exact cross u v
    · exact fun e => (cross v u e.symm).symm
    · rw [j,j]
      exact fun e => congrArg g.j (C.inj e)
  have bnd (x : (P.join Q).V) : s ≤ (f x).val.1 ∧ (f x).val.1 ≤ t := by
    have l := (A.bounds P.z).1.trans_eq A.tgt
    have r := C.src.symm.trans_le (C.bounds Q.o).2
    rcases g.cover x with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [i]
      exact ⟨(A.bounds u).1,(A.bounds u).2.trans r⟩
    · rw [j]
      exact ⟨l.trans (C.bounds u).1,(C.bounds u).2⟩
  refine ⟨f,inj,A.src, (congrArg (fun x : B.V => x.val.1) (j Q.z)).trans C.tgt,bnd,?_,?_⟩
  · intro v l r
    rcases le_total v.val.1 m with h|h
    · obtain ⟨u,e⟩ := A.onto v l h
      exact ⟨g.i u,e⟩
    · obtain ⟨u,e⟩ := C.onto v h r
      exact ⟨g.j u,(j u).trans e⟩
  · intro u v
    refine Iff.trans ?_ (g.adj_iff P.G Q.G (x := u) (y := v)).symm
    constructor
    · intro h
      have side : ((f u).val.1 ≤ m ∧ (f v).val.1 ≤ m) ∨
          (m ≤ (f u).val.1 ∧ m ≤ (f v).val.1) := by
        change _ ∨ _ ∨ _ at h
        omega
      rcases side with ⟨p,q⟩|⟨p,q⟩
      · obtain ⟨x,hx⟩ := A.onto _ (bnd u).1 p
        obtain ⟨y,hy⟩ := A.onto _ (bnd v).1 q
        exact .inl ⟨x,y,(A.adj x y).mp (by rwa [hx,hy]),inj hx,inj hy⟩
      · obtain ⟨x,hx⟩ := C.onto _ p (bnd u).2
        obtain ⟨y,hy⟩ := C.onto _ q (bnd v).2
        exact .inr ⟨x,y,(C.adj x y).mp (by rwa [hx,hy]),inj ((j x).trans hx),inj ((j y).trans hy)⟩
    · rintro (⟨x,y,h,rfl,rfl⟩|⟨x,y,h,rfl,rfl⟩)
      · exact (A.adj x y).mpr h
      · rw [j,j]
        exact (C.adj x y).mpr h

theorem whole (a : Nonempty (Part B P 0 d)) : Nonempty (P.G ≃g B.G) :=
  let ⟨A⟩ := a
  ⟨⟨Equiv.ofBijective A.f ⟨A.inj,fun v => A.onto v (Nat.zero_le _) v.property.1⟩,
    fun {x y} => A.adj x y⟩⟩
end Bridge
