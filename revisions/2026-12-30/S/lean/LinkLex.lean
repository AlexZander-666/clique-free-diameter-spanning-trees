import LinkShape
open G32.Cost G32Address Steps32 Trees32 SimpleGraph
namespace Link32
variable {w n : ℕ}
def Banded {ι : Type} (G : SimpleGraph ι) (l : ι → ℕ) :=
  ∀ ⦃i j⦄, G.Adj i j → l j ≤ l i + 1

def boardG (L : List ℕ) (B : Steps32.Bits w) :=
  Steps32.graph (upper (levels (w+L.length) L).val B).val

theorem lex_image (L : List ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1)
    (G : SimpleGraph (V (w+L.length))) :
    (∃ B : Steps32.Bits w, boardG L B = G) ↔ Banded G (levels _ L).val := by
  classical
  let l := (levels (w+L.length) L).val
  constructor
  · rintro ⟨B,rfl⟩
    exact fun _ _ e => inBand _ _ e
  intro s
  let B : Steps32.Bits w := fun k =>
    if ∃ i j, bandCell l i j ∧ pos l i j = k.val ∧ G.Adj i j then 1 else 0
  have on {i j} (a : bandCell l i j) :
      (boardG L B).Adj i j ↔ G.Adj i j := by
    rw [boardG,cell_eq _ _ a (safeIndex L hw h a)]
    unfold B
    split
    next t =>
      obtain ⟨u,v,b,e,m⟩ := t
      have p : ¬(i < u ∨ i = u ∧ j < v) := fun d => (ordered l a d).ne e.symm
      have q : ¬(u < i ∨ u = i ∧ v < j) := fun d => (ordered l b d).ne e
      have r : i = u := le_antisymm (le_of_not_gt fun d => q (.inl d)) (le_of_not_gt fun d => p (.inl d))
      have z : j = v := le_antisymm (le_of_not_gt fun d => q (.inr ⟨r.symm,d⟩)) (le_of_not_gt fun d => p (.inr ⟨r,d⟩))
      rw [r,z]
      exact iff_of_true rfl m
    next t => exact iff_of_false (by decide) (fun m => t ⟨i,j,a,rfl,m⟩)
  have direct {i j} (a : i < j) : (boardG L B).Adj i j ↔ G.Adj i j := by
    constructor
    · intro e
      exact (on (decide_eq_true ⟨a,inBand _ _ e.symm,inBand _ _ e⟩)).mp e
    · intro e
      exact (on (decide_eq_true ⟨a,s e.symm,s e⟩)).mpr e
  refine ⟨B,?_⟩
  ext i j
  rcases lt_trichotomy i j with a|rfl|a
  · exact direct a
  · simp
  · exact ⟨fun e => ((direct a).mp e.symm).symm,fun e => ((direct a).mpr e.symm).symm⟩

theorem point_count (k : ℕ) (L : List ℕ) :
    (tailPts k L).length = L.sum + L.length := by
  induction L generalizing k with
  | nil => rfl
  | cons b L ih =>
    rw [tailPts,List.length_append,row_len,ih,List.length_cons,List.sum_cons]; omega

theorem seek_xy (k : ℕ) (L : List ℕ) (i : ℕ) (h : i < (tailPts k L).length) :
    (tailPts k L)[i].1 = k+(seek L i).val := by
  induction L generalizing i k with
  | nil => contradiction
  | cons b L ih =>
    simp only [tailPts] at h ⊢
    rw [seek]
    split
    next u =>
      rw [List.getElem_append_left (by rw [row_len]; omega)]
      exact (row_mem.mp (List.getElem_mem _)).1
    next u =>
      rw [List.getElem_append_right (by rw [row_len]; omega),ih,row_len]
      dsimp only; omega

def number (L : List ℕ) (h : L.sum = w) : Ix L ≃ V (w+L.length) :=
  finCongr (by rw [point_count,h])

theorem level_number (L : List ℕ) (h : L.sum = w) (i : Ix L) :
    (levels _ L).val (number L h i) = lev L i :=
  (Nat.zero_add _).symm.trans (seek_xy 0 (0::L) i.val i.isLt).symm

theorem seg_band (L : List ℕ) (B : G32Address.Bits) :
    Banded (G32Address.graph L B) (lev L) := by
  intro i j e
  have t {u v} (m : hit L B u v) :=
    edge_sound (List.of_mem_zip m).1
  unfold lev
  rcases e.2 with a|a
  · exact (t a).2.2.2.1
  have z := (t a).2.2.2.2
  omega
end Link32
namespace Link32
variable {w : ℕ}
theorem seg_image (L : List ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1)
    (G : SimpleGraph (Ix L)) (s : Banded G (lev L)) :
    ∃ B : Steps32.Bits w, G32Address.graph L (List.ofFn B) = G := by
  classical
  let E := edges 0 0 L
  let f (p : Pair) : Fin 2 := if ∃ i j, xy L i = p.1 ∧ xy L j = p.2 ∧ G.Adj i j then 1 else 0
  have fe (i j) : f (xy L i,xy L j) = 1 ↔ G.Adj i j := by
    unfold f
    split
    · rename_i t
      obtain ⟨u,v,e,g,z⟩ := t
      obtain rfl := xy_inj L e
      obtain rfl := xy_inj L g
      exact iff_of_true rfl z
    · rename_i t
      exact iff_of_false (by decide) (fun z => t ⟨i,j,rfl,rfl,z⟩)
  let pad := List.replicate (edgeCap w - E.length) (0 : Fin 2)
  let C := E.map f ++ pad
  have cap : E.length ≤ edgeCap w := by
    have u := band L w hw h
    rw [← edge_len 0] at u
    unfold E; omega
  have c : C.length = edgeCap w := by simp [C,pad]; omega
  obtain ⟨B,e⟩ : ∃ B : Steps32.Bits w, List.ofFn B = C := by
    unfold Steps32.Bits
    exact ⟨fun i => C.get (Fin.cast c.symm i),
      by apply List.ext_getElem; exact (List.length_ofFn).trans c.symm; intro i h1 h2; rw [List.getElem_ofFn]; rfl⟩
  have z : E.zip (List.ofFn B) = E.zip (E.map f) := by
    rw [e]
    simpa only [List.append_nil,List.zip_nil_left] using
      (List.zip_append (l₁ := E) (r₁ := []) (l₂ := E.map f) (r₂ := pad) (by simp))
  have hp (i j) : hit L (List.ofFn B) i j ↔ (xy L i,xy L j) ∈ E ∧ G.Adj i j := by
    unfold hit
    rw [z,zip_map,fe]
  refine ⟨B,?_⟩
  ext i j
  change i ≠ j ∧ (hit _ _ _ _ ∨ hit _ _ _ _) ↔ _
  rw [hp,hp]
  exact ⟨fun x => x.2.elim And.right (fun y => y.2.symm), fun x =>
    ⟨x.ne,(cover_edge x.ne (s x.symm) (s x)).imp (fun m => ⟨m,x⟩) (fun m => ⟨m,x.symm⟩)⟩⟩

def Match (L : List ℕ) (hw : L.sum = w) (A B : Steps32.Bits w) :=
  G32Address.graph L (List.ofFn A) = (boardG L B).comap (number L hw)

theorem both_images (L : List ℕ) (hw : L.sum = w) (h : L.length ≤ 3*w+1) :
    (∀ A, ∃ B, Match L hw A B) ∧ (∀ B, ∃ A, Match L hw A B) := by
  let e := number L hw
  have level (i) : (levels _ L).val i = lev L (e.symm i) := by
    simpa only [show number L hw = e from rfl,Equiv.apply_symm_apply] using level_number L hw (e.symm i)
  constructor
  · intro A
    let H := G32Address.graph L (List.ofFn A)
    have b : Banded (H.comap e.symm) (levels _ L).val := by
      intro i j a
      rw [level,level]
      exact seg_band L _ (comap_adj.mp a)
    obtain ⟨B,q⟩ := (lex_image L hw h _).mpr b
    refine ⟨B,?_⟩
    unfold Match
    rw [q]
    ext i j
    simp only [comap_adj,show number L hw = e from rfl,Equiv.symm_apply_apply,H]
  · intro B
    apply seg_image L hw h
    intro i j a
    rw [← level_number L hw,← level_number L hw]
    exact inBand _ _ (comap_adj.mp a)
end Link32
