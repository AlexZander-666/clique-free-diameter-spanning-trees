import PathsB
namespace Bridge
open SimpleGraph Count25 Count25.Classify Count25.TreeDP Orb
variable {d s n h : ℕ} {B : Band d} {P : Net}

abbrev OnList (E : EdgeList n) (i j : Fin (n+1)) :=
  i ≠ j ∧ ((i,j) ∈ E ∨ (j,i) ∈ E)

theorem listed {E : EdgeList n} {i j : Fin (n+1)} :
    (graph E).Adj i j ↔ OnList E i j :=
  ⟨fun e => ⟨e.ne,test_edges (p := fun x y => (x,y) ∈ E ∨ (y,x) ∈ E)
    (fun _ _ m => ⟨.inl m,.inr m⟩) e⟩,
   fun ⟨ne,m⟩ => m.elim (listed_adj ne) (fun a => (listed_adj (Ne.symm ne) a).symm)⟩

structure Tile (h : ℕ) where
  width : ℕ → ℕ
  dropAt : ℕ → Bool

def Looks (B : Band d) (s : ℕ) (T : Tile h) :=
  s+h ≤ d ∧ ∀ i ≤ h, B.extra (s+i) = T.width i ∧ (B.cut (s+i) ↔ T.dropAt i = true)

abbrev Valid (E : EdgeList n) (T : Tile h) (l k : Fin (n+1) → ℕ) :=
  l 0 = 0 ∧ l (Fin.last n) = h ∧
  (∀ i, l i ≤ h ∧ k i ≤ T.width (l i)) ∧
  (∀ i j, l i = l j → k i = k j → i = j) ∧
  (∀ i : Fin (h+1), T.width i ≤ 2 ∧
    ∀ j : Fin 3, j.val ≤ T.width i → ∃ u, l u = i.val ∧ k u = j.val) ∧
  (∀ i j, (l i+1 = l j ∨ l j+1 = l i ∨
    (l i = l j ∧ k i ≠ k j ∧ ¬ (T.dropAt (l i) = true ∧ k i+k j = 1))) ↔ OnList E i j)

def Maps (E : EdgeList n) (T : Tile h) :=
  ∀ {d s : ℕ} {B : Band d} {P : Net}, Based E P → Looks B s T →
    Nonempty (Part B P s (s+h))

theorem certifyMap {E : EdgeList n} {T : Tile h} (l k : Fin (n+1) → ℕ)
    (c : Valid E T l k) : Maps E T := by
  rintro d s B P ⟨g,a,b⟩ ⟨bound,w⟩
  obtain ⟨l0,lh,ok,inj,onto,adj⟩ := c
  let f : Fin (n+1) → B.V := fun i => ⟨(s+l i,k i),
    (Nat.add_le_add_left (ok i).1 s).trans bound,
    (ok i).2.trans_eq (w _ (ok i).1).1.symm⟩
  refine ⟨fun u => f (g.symm u),?_,?_,?_,?_,?_,?_⟩
  · intro u v e
    have t := congrArg Subtype.val e
    exact g.symm.injective (inj _ _ (Nat.add_left_cancel (congrArg Prod.fst t)) (congrArg Prod.snd t))
  · rw [← a,g.symm_apply_apply]
    exact congrArg (s+·) l0
  · rw [← b,g.symm_apply_apply]
    exact congrArg (s+·) lh
  · exact fun _ => ⟨Nat.le_add_right _ _,Nat.add_le_add_left (ok _).1 _⟩
  · intro v low high
    let i : Fin (h+1) := ⟨v.val.1-s,by omega⟩
    have e : s+i.val = v.val.1 := Nat.add_sub_of_le low
    have y : v.val.2 ≤ T.width i.val := v.property.2.trans_eq
      ((congrArg B.extra e.symm).trans (w _ (Nat.le_of_lt_succ i.isLt)).1)
    obtain ⟨u,p,q⟩ := (onto i).2 ⟨v.val.2,Nat.lt_succ_of_le (y.trans (onto i).1)⟩ y
    refine ⟨g u,?_⟩
    rw [g.symm_apply_apply]
    exact Subtype.ext (Prod.ext ((congrArg (s+·) p).trans e) q)
  · intro u v
    refine Iff.trans ?_ g.symm.map_adj_iff
    generalize g.symm u = i
    generalize g.symm v = j
    refine Iff.trans ?_ ((adj i j).trans listed.symm)
    simp only [Band.G,f,(w _ (ok i).1).2,Nat.add_assoc,Nat.add_right_inj]
end Bridge
