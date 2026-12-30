import BridgeWitness

namespace Bridge.Coords
open SimpleGraph Count25 Count25.Local Count25.TreeDP Orb.Matching Bridge.Freq

abbrev Graphs (f : Bool) := Subtype (Maximal (levels f) 4)
abbrev Masks (f : Bool) := Subtype (Survives f)

theorem reads (f : Bool) {G : SimpleGraph (Fin 7)} (m : Maximal (levels f) 4 G) :
    Survives f (read f G) := by
  cases f
  · obtain ⟨E,h,rfl⟩ := (cell1321_4.all G).mp m
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp h
    rw [decodeList false (quality1321_4.1 a t)]
    exact all1321 a t
  · obtain ⟨E,h,rfl⟩ := (cell1231_4.all G).mp m
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp h
    rw [decodeList true (quality1231_4.1 a t)]
    exact all1231 a t

def send (f : Bool) (g : Graphs f) : Masks f := ⟨read f g.val,reads f g.property⟩

theorem bijection (f : Bool) : Function.Bijective (send f) := by
  have eq : Nat.card (Graphs f) = Nat.card (Masks f) := by
    cases f
    · exact cell1321_4.count.trans table.2.symm
    · exact cell1231_4.count.trans table.1.symm
  have pos : 0 < Nat.card (Masks f) := by
    cases f
    · exact Nat.zero_lt_of_lt (show 1 < 22 by decide) |>.trans_eq table.2.symm
    · exact Nat.zero_lt_of_lt (show 1 < 40 by decide) |>.trans_eq table.1.symm
  have : Finite (Masks f) := (Nat.card_pos_iff.mp pos).2
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun a b e => Subtype.ext (faithful f a.property.1.1 b.property.1.1 (congrArg Subtype.val e)),eq⟩

theorem every (f : Bool) (F : Full) :
    Survives f F ↔ ∃ G, Maximal (levels f) 4 G ∧ read f G = F := by
  constructor
  · intro s
    obtain ⟨g,h⟩ := (bijection f).2 ⟨F,s⟩
    exact ⟨g.val,g.property,congrArg Subtype.val h⟩
  · rintro ⟨G,h,rfl⟩
    exact reads f h

theorem iff_survives (f : Bool) {G : SimpleGraph (Fin 7)} (g : Layered G 0 (levels f)) :
    Maximal (levels f) 4 G ↔ Survives f (read f G) := by
  refine ⟨reads f,?_⟩
  intro s
  obtain ⟨H,m,e⟩ := (every ..).mp s
  exact (faithful f m.1.1 g e) ▸ m

def Added (G : SimpleGraph (Fin 7)) :=
  Maximal l1231 4 G ∧ ¬ ∃ H, Maximal l1321 4 H ∧ read false H = read true G

theorem extra_iff {G : SimpleGraph (Fin 7)} (g : Layered G 0 l1231) :
    Added G ↔ ∃ (p : A ↪ B) (k : B), read true G = complete (extra p k) := by
  have first : Maximal l1231 4 G ↔ Survives true (read true G) := iff_survives true g
  have other : (∃ H, Maximal l1321 4 H ∧ read false H = read true G) ↔
      Survives false (read true G) := (every false _).symm
  unfold Added
  rw [first,other,restore,restore]
  constructor
  · rintro ⟨⟨ca,e⟩,n⟩
    obtain ⟨p,k,h⟩ := (newIff _).mp ⟨ca,fun q => n ⟨q,e⟩⟩
    exact ⟨p,k,e.symm.trans (congrArg complete h.symm)⟩
  · rintro ⟨p,k,e⟩
    rw [e]
    exact ⟨⟨extraOK p k,rfl⟩,fun h => ((newIff _).mpr ⟨p,k,rfl⟩).2 h.1⟩

theorem additional : Nat.card (Subtype Added) = 18 := by
  let select : New → Subtype Added := fun u =>
    let F := complete (extra u.1 u.2)
    have m : Survives true F := (restore true F).mpr ⟨extraOK u.1 u.2,rfl⟩
    let G := Classical.choose ((every true F).mp m)
    have h := Classical.choose_spec ((every true F).mp m)
    ⟨G,(extra_iff h.1.1.1).mpr ⟨u.1,u.2,h.2⟩⟩
  have chk (u : New) : read true (select u).val = complete (extra u.1 u.2) :=
    (Classical.choose_spec ((every true _).mp ((restore true (complete (extra u.1 u.2))).mpr
      ⟨extraOK u.1 u.2,rfl⟩))).2
  have inj : Function.Injective select := by
    intro u v h
    have e := (chk u).symm.trans ((congrArg (fun x => read true (Subtype.val x)) h).trans (chk v))
    exact Sum.inr.inj (bothInj (a₁ := Sum.inr u) (a₂ := Sum.inr v) (congrArg Prod.fst e))
  have sur : Function.Surjective select := by
    intro g
    obtain ⟨p,k,e⟩ := (extra_iff g.property.1.1.1).mp g.property
    exact ⟨(p,k),Subtype.ext (faithful true (select (p,k)).property.1.1.1
      g.property.1.1.1 ((chk (p,k)).trans e.symm))⟩
  exact (Nat.card_congr (Equiv.ofBijective select ⟨inj,sur⟩)).symm.trans eighteen
end Bridge.Coords
