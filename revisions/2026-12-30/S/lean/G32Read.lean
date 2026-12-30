import G32Profile
open Count25 Count25.Layout Count25.Rule SimpleGraph G32.Cost
namespace G32Address
abbrev Bits := List (Fin 2)
def hit (L : List ℕ) (B : Bits) (i j : Ix L) : Prop :=
  ((xy L i,xy L j),1) ∈ (edges 0 0 L).zip B

def graph (L : List ℕ) (B : Bits) : SimpleGraph (Ix L) where
  Adj i j := i ≠ j ∧ (hit L B i j ∨ hit L B j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance adjTest (L : List ℕ) (B : Bits) : DecidableRel (graph L B).Adj := by
  intro i j
  unfold graph hit
  dsimp
  infer_instance

instance test (L : List ℕ) (B : Bits) : Decidable (Layered (graph L B) 0 (lev L)) :=
  decidable_of_iff
    ((∀ x, lev L x = 0 → (0 : Ix L) = x) ∧
     (∀ i j, (graph L B).Adj i j → lev L j ≤ lev L i + 1) ∧
     (∀ x, 0 < lev L x → ∃ y, (graph L B).Adj y x ∧ lev L y + 1 = lev L x))
    ⟨fun h => ⟨rfl,h.1,fun {_ _} m => h.2.1 _ _ m,h.2.2⟩,
      fun h => ⟨h.unique,fun _ _ m => h.band m,h.prev⟩⟩

def piece (L : List ℕ) (B : Bits) : Option Net :=
  if h : Layered (graph L B) 0 (lev L) then
    some { V := Ix L, G := graph L B, o := 0, z := last L, conn := h.connected }
  else none

/-- A mark consumes one bit, which must be set. No bit is spent for a shared point. -/
def strip (b : Bool) (B : Bits) : Option Bits :=
  if b then if B.head? = some 1 then some B.tail else none else some B

def read : Bool → Runs → Bits → Option (List Net)
  | b, [], B => (strip b B).map fun _ => []
  | b, (L,c)::R, B =>
    match strip b B with
    | none => none
    | some T => do
      let n := (edges 0 0 L).length
      let P ← piece L (T.take n)
      let S ← read c R (T.drop n)
      return P :: S

def decode {w : ℕ} (a : Address w) : Option (Code w) :=
  (read (first a) (shape a) (List.ofFn a.2)).map (·,mark a)

theorem zip_map (E : List Pair) (f : Pair → Fin 2) (p : Pair) :
    (p,(1 : Fin 2)) ∈ E.zip (E.map f) ↔ p ∈ E ∧ f p = 1 := by
  induction E with
  | nil => simp
  | cons x E ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq,ih]
    by_cases h : p = x
    · subst x; simp only [true_and, true_or, eq_comm (a := (1 : Fin 2))]; tauto
    · simp [h]

theorem encode_graph (L : List ℕ) (G : SimpleGraph (Ix L)) (h : Layered G 0 (lev L)) :
    ∃ B : Bits, B.length = (edges 0 0 L).length ∧ graph L B = G := by
  classical
  let f (p : Pair) : Fin 2 := if ∃ i j, xy L i = p.1 ∧ xy L j = p.2 ∧ G.Adj i j
    then 1 else 0
  let E := edges 0 0 L
  let B := E.map f
  have fe (i j) : f (xy L i,xy L j) = 1 ↔ G.Adj i j := by
    unfold f
    split
    · rename_i m
      obtain ⟨s,t,x,y,z⟩ := m
      obtain rfl := xy_inj L x
      obtain rfl := xy_inj L y
      exact iff_of_true rfl z
    · rename_i m
      exact iff_of_false (by decide) (fun a => m ⟨i,j,rfl,rfl,a⟩)
  have hp (i j) : hit L B i j ↔ (xy L i,xy L j) ∈ E ∧ G.Adj i j :=
    (zip_map E f _).trans (and_congr_right fun _ => fe i j)
  refine ⟨B,by simp [B,E],?_⟩
  ext i j
  change i ≠ j ∧ (hit L B i j ∨ hit L B j i) ↔ _
  rw [hp,hp]
  exact ⟨fun x => x.2.elim And.right (fun y => y.2.symm), fun x =>
    ⟨x.ne,(cover_edge x.ne (h.band x.symm) (h.band x)).imp
      (fun m => ⟨m,x⟩) (fun m => ⟨m,x.symm⟩)⟩⟩

theorem piece_exact (P : Net) [Fintype P.V] (h : P.Rooted) :
    ∃ B : Bits, B.length = (edges 0 0 (widths P)).length ∧
      ∃ Q, piece (widths P) B = some Q ∧ Q.Same P ∧ Q.V = Fin (Nat.card Q.V) := by
  let L := widths P
  obtain ⟨e,o,z,l⟩ := align h
  let G := P.G.comap e
  let g : G ≃g P.G := Iso.comap e P.G
  have c : G.Connected := g.connected_iff.mpr P.conn
  have level : G.dist 0 = lev L := funext fun i =>
    (metric_iso g c _ _).symm.trans ((congrArg (fun x => P.G.dist x (e i)) o).trans (l i))
  have layer : Layered G 0 (lev L) := level ▸ bfs_layered c 0
  obtain ⟨B,n,E⟩ := encode_graph L G layer
  have back (J : SimpleGraph (Ix L)) (eq : J = G) (u : J.Connected) :
      let Q : Net := { V := Ix L, G := J, o := 0, z := last L, conn := u }
      Q.Same P ∧ Q.V = Fin (Nat.card Q.V) := by
    subst J
    exact ⟨⟨g,o,z⟩,congrArg Fin (Nat.card_fin _).symm⟩
  refine ⟨B,n,?_⟩
  have t : Layered (graph L B) 0 (lev L) := E.symm ▸ layer
  unfold piece
  rw [dif_pos t]
  exact ⟨_,rfl,back _ E t.connected⟩
end G32Address
