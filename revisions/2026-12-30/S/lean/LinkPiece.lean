import LinkJoin
open G32Address Count25 SimpleGraph
namespace Link32
noncomputable section
def agree : Option Net → Option Net → Prop
  | none,none => True
  | some P,some Q => P.Same Q
  | _,_ => False

def attach (X Y : Option Net) := X.bind fun P => Y.map (P.join ·)

theorem paste {L R : List ℕ} {B C : Bits} {X Y : Option Net}
    (h : Ends L) (n : (edges 0 0 L).length = B.length)
    (u : agree (piece L B) X) (v : agree (piece R C) Y) :
    agree (piece (L++R) (B++C)) (attach X Y) := by
  let g := boundary L R h
  have e := layer_split (B := B) (C := C) g h n
  unfold piece at *
  split
  next s =>
    obtain ⟨a,b⟩ := e.mp s
    rw [dif_pos a] at u
    rw [dif_pos b] at v
    cases X with
    | none => contradiction
    | some P =>
      cases Y with
      | none => contradiction
      | some Q =>
        let A : Net := ⟨Ix L,G32Address.graph L B,0,last L,a.connected⟩
        let D : Net := ⟨Ix R,G32Address.graph R C,0,last R,b.connected⟩
        let W : Net := ⟨Ix (L++R),G32Address.graph (L++R) (B++C),0,last _,s.connected⟩
        have t : (A.join D).Same W := W.same_of_join (A := A) (B := D) g.g
          g.a.symm g.b.symm (join_graph g h n) g.root g.tip
        exact t.symm.trans (A.join_same D P Q u v)
  next s =>
    by_cases a : Layered (G32Address.graph L B) 0 (lev L)
    · have b := fun t => s (e.mpr ⟨a,t⟩)
      rw [dif_neg b] at v
      cases Y <;> cases X <;> first | contradiction | exact True.intro
    · rw [dif_neg a] at u
      cases X <;> first | contradiction | exact True.intro

theorem point_ok (B : Bits) : agree (piece [] B) (some Net.point) := by
  have t : Layered (G32Address.graph [] B) 0 (lev []) := by
    refine ⟨rfl,fun i _ => Fin.ext (by change 0 = i.val; have : i.val < 1 := i.isLt; omega),?_,?_⟩
    · intro i j h
      exact (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim
    · intro i a
      have z : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst i; exact (Nat.lt_irrefl 0 a).elim
  rw [piece,dif_pos t]
  let e : G32Address.graph [] B ≃g Net.point.G :=
    ⟨Equiv.refl _,fun {i j} => by
      have z : i = j := Subsingleton.elim (α := Fin 1) i j
      subst j; simp⟩
  exact ⟨e,rfl,rfl⟩

theorem link_ok : agree (piece [0] [1]) (some Net.link) := by
  have t : Layered (G32Address.graph [0] [1]) 0 (lev [0]) := by decide
  rw [piece,dif_pos t]
  let e : G32Address.graph [0] [1] ≃g Net.link.G :=
    ⟨Equiv.refl _,fun {i j} => by
      change Net.link.G.Adj i j ↔ _
      have m : Net.link.G.Adj (0 : Fin 2) (1 : Fin 2) := Net.link_adj
      have d : (G32Address.graph [0] [1]).Adj 0 1 := by decide
      have all : ∀ i j : Fin 2, Net.link.G.Adj i j ↔ (G32Address.graph [0] [1]).Adj i j :=
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl),iff_of_true m d⟩,
          Fin.forall_fin_two.mpr ⟨iff_of_true m.symm d.symm,iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)⟩⟩
      exact all i j⟩
  exact ⟨e,rfl,rfl⟩

theorem link_bad : piece [0] [0] = none := by rfl

theorem prefix_ok {L : List ℕ} {B : Bits} {X : Option Net}
    (t : agree (piece L B) X) :
    agree (piece (0::L) (1::B)) (X.map (fun P => P.extend 1)) :=
  paste (L := [0]) (B := [1]) (R := L) (C := B) (by rfl) rfl link_ok t

theorem prefix_bad (L : List ℕ) (B : Bits) : piece (0::L) (0::B) = none := by
  have u := layer_split (B := [0]) (C := B) (boundary [0] L rfl) rfl rfl
  have a : ¬Layered (G32Address.graph [0] [0]) 0 (lev [0]) := by decide
  exact dif_neg (fun v => a (u.mp v).1)
end
end Link32
