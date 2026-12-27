import Count25.Metric

/-! # Exact clique and order laws; canonical realizations of a cut -/

open SimpleGraph
namespace Count25
namespace Glue
variable {A B V : Type} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℕ}
variable (g : Glue A B V)

theorem left_emb (G : SimpleGraph A) (H : SimpleGraph B) : G ⊑ g.join G H :=
  (congrArg (fun K ↦ K ⊑ g.join G H) (g.left_eq G H)).mp
    (Embedding.comap g.i _).isContained

theorem right_emb (G : SimpleGraph A) (H : SimpleGraph B) : H ⊑ g.join G H :=
  (congrArg (fun K ↦ K ⊑ g.join G H) (g.right_eq G H)).mp
    (Embedding.comap g.j _).isContained

theorem incl_case {S : Finset V} (hr : 1 < r) (h : (g.join G H).IsNClique r S)
    (side : ∀ x ∈ S, ∃ u, g.i u = x) (hf : G.CliqueFree r) : False :=
  have mapped : (G.map g.i).IsNClique r S :=
    ⟨fun x hx y hy ne ↦
      let ⟨u,hu⟩ := side x hx
      let ⟨v,hv⟩ := side y hy
      have e : (g.join G H).Adj (g.i u) (g.i v) :=
        (congrArg₂ (g.join G H).Adj hu hv).mpr (h.isClique hx hy ne)
      have eu : G.Adj u v :=
        (congrArg (fun K : SimpleGraph A ↦ K.Adj u v) (g.left_eq G H)).mp (comap_adj.mpr e)
      (map_adj g.i _ _ _).mpr ⟨u,v,eu,hu,hv⟩,h.card_eq⟩
  let ⟨_,hc,_⟩ := (isNClique_map_iff hr).mp mapped
  hf _ hc

theorem clique_join (hr : 1 < r) :
    (g.join G H).CliqueFree r ↔ G.CliqueFree r ∧ H.CliqueFree r :=
  ⟨fun h ↦ ⟨h.comap (g.left_emb G H),h.comap (g.right_emb G H)⟩,
    fun ⟨hg,hh⟩ S hc ↦
      haveI := Classical.propDecidable (∀ x ∈ S, ∃ a, g.i a = x)
      if side : ∀ x ∈ S, ∃ a, g.i a = x then g.incl_case hr hc side hg
      else
        let ⟨x,hx,hno⟩ := Classical.not_forall.mp side |>.imp (fun _ h ↦ Classical.not_imp.mp h)
        have side' : ∀ y ∈ S, ∃ b, g.j b = y :=
          fun y hy ↦ (Classical.em (x = y)).elim
            (fun e ↦
              let ⟨v,hv⟩ := (g.cover x).resolve_left hno
              ⟨v,hv.trans e⟩)
            (fun e ↦ ((g.adj_iff G H).mp (hc.isClique hx hy e)).elim
              (fun ⟨u,_,_,hu,_⟩ ↦ (hno ⟨u,hu⟩).elim)
              (fun ⟨_,v,_,_,hv⟩ ↦ ⟨v,hv⟩))
        g.flip.incl_case hr
          ((congrArg (fun K : SimpleGraph V ↦ K.IsNClique r S) (g.flip_join G H)).mpr hc) side' hh⟩


/-- Pointed sum on a concrete finite type, with the left copy keeping the common point. -/
abbrev Space (A : Type) {B : Type} (b : B) := A ⊕ {y : B // y ≠ b}

noncomputable def inject (a : A) (b : B) (y : B) : Space A b :=
  letI : DecidableEq B := Classical.typeDecidableEq _
  if h : y = b then Sum.inl a else Sum.inr ⟨y,h⟩

def cutP (a : A) (b : B) : Space A b → A := Sum.elim id fun _ ↦ a
def cutQ (A : Type) (b : B) : Space A b → B := Sum.elim (fun _ ↦ b) Subtype.val

theorem inj_eq (a : A) (b : B) : inject a b b = Sum.inl a := dif_pos rfl

theorem inj_ne (a : A) {y b : B} (h : y ≠ b) :
    inject a b y = Sum.inr ⟨y,h⟩ := dif_neg h

theorem cutP_inject (a : A) (b y : B) : cutP a b (inject a b y) = a :=
  (Classical.em (y = b)).elim
    (fun e ↦ congrArg (cutP a b) ((congrArg (inject a b) e).trans (inj_eq a b)))
    (fun e ↦ congrArg (cutP a b) (inj_ne a e))

theorem cutQ_inject (a : A) (b y : B) : cutQ A b (inject a b y) = y :=
  (Classical.em (y = b)).elim
    (fun e ↦ (congrArg (cutQ A b) ((congrArg (inject a b) e).trans (inj_eq a b))).trans e.symm)
    (fun e ↦ congrArg (cutQ A b) (inj_ne a e))

noncomputable def basic (a : A) (b : B) : Glue A B (Space A b) where
  i := ⟨Sum.inl,fun _ _ e ↦ Sum.inl.inj e⟩
  j := ⟨inject a b, Function.LeftInverse.injective (cutQ_inject a b : Function.LeftInverse
      (cutQ A b) (inject a b))⟩
  a := a
  b := b
  meet := (inj_eq a b).symm
  cover x := match x with
    | .inl u => Or.inl ⟨u,rfl⟩
    | .inr v => Or.inr ⟨v.val,inj_ne a v.property⟩
  p := cutP a b
  q := cutQ A b
  pi _ := rfl
  pj := cutP_inject a b
  qi _ := rfl
  qj := cutQ_inject a b


def assemble : Space A g.b → V := Sum.elim g.i (fun v ↦ g.j v.val)

theorem meet_only {x : A} {y : B} (h : g.i x = g.j y) : y = g.b :=
  (g.qj y).symm.trans ((congrArg g.q h.symm).trans (g.qi x))

theorem assemble_inj : Function.Injective g.assemble :=
  fun x y ↦ match x,y with
  | .inl _, .inl _ => fun e ↦ congrArg Sum.inl (g.i.injective e)
  | .inl _, .inr d => fun e ↦ (d.property (g.meet_only e)).elim
  | .inr b, .inl _ => fun e ↦ (b.property (g.meet_only e.symm)).elim
  | .inr _, .inr _ => fun e ↦ congrArg Sum.inr (Subtype.ext (g.j.injective e))

theorem assemble_j (y : B) : g.assemble (inject g.a g.b y) = g.j y :=
  (Classical.em (y = g.b)).elim
    (fun e ↦ (congrArg g.assemble
      ((congrArg (inject g.a g.b) e).trans (inj_eq g.a g.b))).trans
        (g.meet.trans (congrArg g.j e.symm)))
    (fun e ↦ congrArg g.assemble (inj_ne g.a e))

theorem assemble_surj : Function.Surjective g.assemble :=
  fun x ↦ (g.cover x).elim
    (fun ⟨u,hu⟩ ↦ ⟨Sum.inl u,hu⟩)
    (fun ⟨v,hv⟩ ↦ ⟨inject g.a g.b v,(g.assemble_j v).trans hv⟩)

noncomputable def spaceEquiv : Space A g.b ≃ V :=
  Equiv.ofBijective g.assemble ⟨g.assemble_inj, g.assemble_surj⟩

include g in
theorem plus_one [Finite A] [Finite B] : Nat.card V + 1 = Nat.card A + Nat.card B :=
  letI : DecidableEq B := Classical.typeDecidableEq _
  have one : Nat.card {y : B // y = g.b} = 1 :=
    letI : Unique {y : B // y = g.b} :=
      ⟨⟨⟨g.b,rfl⟩⟩,fun y ↦ Subtype.ext y.property⟩
    Nat.card_unique
  have eb : 1 + Nat.card {y : B // y ≠ g.b} = Nat.card B :=
    (congrArg (· + _) one.symm).trans
      (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl (fun y ↦ y = g.b))))
  have eg : Nat.card V = Nat.card A + Nat.card {y : B // y ≠ g.b} :=
    (Nat.card_congr g.spaceEquiv).symm.trans Nat.card_sum
  by omega


variable {X Y : Type} {L : SimpleGraph X} {R : SimpleGraph Y}

/-- Realize the same union on any prescribed pair of labelled copies of the two sides. -/
def relabel (e : X ≃ A) (f : Y ≃ B) (x : X) (y : Y) (ex : e x = g.a) (fy : f y = g.b) :
    Glue X Y V where
  i := e.toEmbedding.trans g.i
  j := f.toEmbedding.trans g.j
  a := x
  b := y
  meet := (congrArg g.i ex).trans (g.meet.trans (congrArg g.j fy.symm))
  cover t := (g.cover t).imp
    (fun ⟨u,h⟩ ↦ ⟨e.symm u, (congrArg g.i (e.apply_symm_apply u)).trans h⟩)
    (fun ⟨u,h⟩ ↦ ⟨f.symm u, (congrArg g.j (f.apply_symm_apply u)).trans h⟩)
  p := e.symm ∘ g.p
  q := f.symm ∘ g.q
  pi u := (congrArg e.symm (g.pi (e u))).trans (e.symm_apply_apply u)
  pj u := (congrArg e.symm ((g.pj (f u)).trans ex.symm)).trans (e.symm_apply_apply x)
  qi u := (congrArg f.symm ((g.qi (e u)).trans fy.symm)).trans (f.symm_apply_apply y)
  qj u := (congrArg f.symm (g.qj (f u))).trans (f.symm_apply_apply u)

theorem maps_join {W : Type} (k : Glue X Y W) (e : L ≃g G) (f : R ≃g H)
    (φ : W ≃ V) (hi : ∀ u, φ (k.i u) = g.i (e u)) (hj : ∀ v, φ (k.j v) = g.j (f v))
    (a b : W) : (g.join G H).Adj (φ a) (φ b) ↔ (k.join L R).Adj a b :=
  (g.adj_iff G H).trans (Iff.trans
    ⟨fun t ↦ t.imp
       (fun ⟨_,_,h,hu,hv⟩ ↦
         have ret : ∀ c, φ (k.i (e.symm c)) = g.i c :=
           fun c ↦ (hi _).trans (congrArg g.i (e.apply_symm_apply c))
         ⟨_,_,e.symm.map_adj_iff.mpr h,φ.injective ((ret _).trans hu),φ.injective ((ret _).trans hv)⟩)
       (fun ⟨_,_,h,hu,hv⟩ ↦
         have ret : ∀ c, φ (k.j (f.symm c)) = g.j c :=
           fun c ↦ (hj _).trans (congrArg g.j (f.apply_symm_apply c))
         ⟨_,_,f.symm.map_adj_iff.mpr h,φ.injective ((ret _).trans hu),φ.injective ((ret _).trans hv)⟩),
     fun t ↦ t.imp
       (fun ⟨u,v,h,hu,hv⟩ ↦ ⟨_,_,e.map_adj_iff.mpr h,
          (hi u).symm.trans (congrArg φ hu),(hi v).symm.trans (congrArg φ hv)⟩)
       (fun ⟨u,v,h,hu,hv⟩ ↦ ⟨_,_,f.map_adj_iff.mpr h,
          (hj u).symm.trans (congrArg φ hu),(hj v).symm.trans (congrArg φ hv)⟩)⟩
    (k.adj_iff L R).symm)

theorem realize (e : L ≃g G) (f : R ≃g H) (x : X) (y : Y)
    (ex : e x = g.a) (fy : f y = g.b) :
    ∃ φ : (basic x y).join L R ≃g g.join G H,
      (∀ u, φ ((basic x y).i u) = g.i (e u)) ∧
      (∀ v, φ ((basic x y).j v) = g.j (f v)) :=
  let k := g.relabel e.toEquiv f.toEquiv x y ex fy
  have hi : ∀ u, k.spaceEquiv ((basic x y).i u) = g.i (e u) := fun _ ↦ rfl
  have hj : ∀ v, k.spaceEquiv ((basic x y).j v) = g.j (f v) := k.assemble_j
  ⟨⟨k.spaceEquiv, fun {_ _} ↦ g.maps_join (basic x y) e f k.spaceEquiv hi hj _ _⟩, hi,hj⟩

end Glue
end Count25
