import Count25.Enumerate
import Count25.Layers

/-! # Certified local upper bounds and equality over *all* band subgraphs -/
open SimpleGraph
namespace Count25
namespace Cover
open TreeDP
variable {V : Type} {G H : SimpleGraph V} {u v : V} {b c : ℕ}
  {W : SimpleGraph V → Prop} {L : List (V × V)}

/-- Both parts refer to the actual edges of G, with no assumed saturation. -/
def Bound (G : SimpleGraph V) (b : ℕ) (W : SimpleGraph V → Prop) : Prop :=
  tau G ≤ b ∧ (tau G = b → W G)

theorem mono [Finite V] (h : G ≤ H) : tau G ≤ tau H :=
  Set.ncard_le_ncard (trees_subset h)

theorem strict_eq [Finite V] (h : G ≤ H) (hpos : 0 < tau H) (eq : tau G = tau H) :
    G = H :=
  let ⟨_T, hT, ht⟩ := (Set.ncard_pos (Trees H).toFinite).mp hpos
  le_antisymm h fun {_ _} e ↦ Classical.byContradiction fun hno ↦
    Nat.not_lt_of_ge eq.ge (tau_strict (ht.connected.mono hT) h e hno)

theorem lower [Finite V] (h : G ≤ H) (eq : tau H = c) (lt : c < b) : Bound G b W :=
  have s := (mono h).trans_lt (eq.trans_lt lt)
  ⟨s.le, fun e ↦ (s.ne e).elim⟩

theorem tie [Finite V] (h : G ≤ H) (eq : tau H = b) (pos : 0 < b) (hw : W H) :
    Bound G b W :=
  ⟨(mono h).trans_eq eq, fun e ↦
    (congrArg W (strict_eq h (pos.trans_eq eq.symm) (e.trans eq.symm))).mpr hw⟩

def Absent (G : SimpleGraph V) : List (V × V) → Prop
  | [] => True
  | e :: R => ¬ G.Adj e.1 e.2 ∧ Absent G R

theorem absent {D : List (V × V)} {e : V × V} (h : Absent G D) (he : e ∈ D) : ¬G.Adj e.1 e.2 :=
  match D with
  | [] => (List.not_mem_nil he).elim
  | _ :: _ => (List.mem_cons.mp he).elim
    (fun eq ↦ (congrArg (fun p ↦ ¬ G.Adj p.1 p.2) eq).mpr h.1) (absent h.2)

theorem has {L : List (V × V)} {e : V × V} (he : e ∈ L) : edge e.1 e.2 ≤ graph L :=
  match L with
  | [] => (List.not_mem_nil he).elim
  | _ :: _ => (List.mem_cons.mp he).elim
    (fun eq ↦ (congrArg (fun p ↦ edge p.1 p.2) eq).trans_le le_sup_left)
    (fun h ↦ (has h).trans le_sup_right)

theorem occurs {L : List (V × V)} (e : (graph L).Adj u v) : ∃ p ∈ L, (edge p.1 p.2).Adj u v :=
  match L with
  | [] => False.elim e
  | a :: _ => ((sup_adj _ _ _ _).mp e).elim
    (fun h ↦ ⟨a,List.mem_cons_self,h⟩)
    (fun h ↦
      let ⟨b,hb,he⟩ := occurs h
      ⟨b,List.mem_cons_of_mem _ hb,he⟩)

theorem pull_adj {x y : V} (e : (edge x y).Adj u v) (h : G.Adj u v) : G.Adj x y :=
  ((edge_adj _ _ _ _).mp e).1.elim
    (fun ⟨a,b⟩ ↦ (congrArg₂ G.Adj a b).mp h)
    (fun ⟨a,b⟩ ↦ ((congrArg₂ G.Adj a b).mp h).symm)

/-- Kernel checks U ⊆ L ∪ D. On the same labelled graph, D has been proved absent. -/
theorem mask [DecidableEq V] {U : List (V × V)} (hu : G ≤ graph U)
    (L D : List (V × V)) (cover : (U.all fun e ↦ L.contains e || D.contains e) = true)
    (ha : Absent G D) : G ≤ graph L :=
  fun {_ _} h ↦
    let ⟨p,hp,ep⟩ := occurs (hu h)
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp cover p hp)).elim
      (fun t ↦ has (List.contains_iff_mem.mp t) ep)
      (fun t ↦ (absent ha (List.contains_iff_mem.mp t) (pull_adj ep h)).elim)

def Row (G : SimpleGraph V) (u : V) : List V → Prop
  | [] => True
  | v :: R => G.Adj u v ∧ Row G u R

def Complete (G : SimpleGraph V) : List V → Prop
  | [] => True
  | u :: R => Row G u R ∧ Complete G R

theorem row {Q : List V} (h : Row G u Q) (hv : v ∈ Q) : G.Adj u v :=
  match Q with
  | [] => (List.not_mem_nil hv).elim
  | _ :: _ => (List.mem_cons.mp hv).elim (fun e ↦ (congrArg (G.Adj u) e).mpr h.1)
      (row h.2)

theorem complete {Q : List V} (h : Complete G Q) (hu : u ∈ Q) (hv : v ∈ Q) (ne : u ≠ v) :
    G.Adj u v :=
  match Q with
  | [] => (List.not_mem_nil hu).elim
  | _ :: _ => (List.mem_cons.mp hu).elim
      (fun a ↦ (List.mem_cons.mp hv).elim
        (fun b ↦ (ne (a.trans b.symm)).elim)
        (fun m ↦ (congrArg (fun x ↦ G.Adj x v) a).mpr (row h.1 m)))
      (fun m ↦ (List.mem_cons.mp hv).elim
        (fun b ↦ (congrArg (G.Adj u) b).mpr (row h.1 m).symm)
        (fun n ↦ complete h.2 m n ne))

theorem notComplete [DecidableEq V] {r : ℕ} (hc : G.CliqueFree r)
    (Q : List V) (hQ : Q.toFinset.card = r) : ¬Complete G Q :=
  fun h ↦ hc _ ⟨fun _ a _ b ↦ complete h (List.mem_toFinset.mp a) (List.mem_toFinset.mp b),hQ⟩

variable {n : ℕ} {K : SimpleGraph (Fin n)} {l : Fin n → ℕ} {o : Fin n}

/-- An independently checked upper edge list, derived solely from the BFS band condition. -/
theorem band (h : Layered K o l) (U : List (Fin n × Fin n))
    (chk : ∀ i j : Fin n, i < j → l j ≤ l i + 1 → (i,j) ∈ U) : K ≤ graph U :=
  fun {_ _} e ↦
    have forward : ∀ {a b}, K.Adj a b → a < b → (graph U).Adj a b :=
      fun {_ _} hab lt ↦ has (chk _ _ lt (h.band hab))
        ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hab.ne⟩)
    (lt_or_gt_of_ne e.ne).elim (forward e) (fun lt ↦ (forward e.symm lt).symm)

theorem noPrev (h : Layered K o l) (v : Fin n) (pos : 0 < l v)
    (D : List (Fin n × Fin n)) (chk : ∀ u, l u + 1 = l v → (u,v) ∈ D) (ha : Absent K D) :
    False :=
  let ⟨u,hu,e⟩ := h.prev v pos
  absent ha (chk u e) hu

/-- The equality conclusion is an exact list of labelled graphs. -/
def Winners (U : List (List (V × V))) (G : SimpleGraph V) : Prop :=
  ∃ L ∈ U, G = graph L

def AllCount (b : ℕ) : List (List (V × V)) → Prop
  | [] => True
  | E :: R => tau (graph E) = b ∧ AllCount b R

theorem of_list {U : List (List (V × V))} (h : AllCount b U) (m : L ∈ U) :
    tau (graph L) = b :=
  match U with
  | [] => (List.not_mem_nil m).elim
  | _ :: _ => (List.mem_cons.mp m).elim (fun e ↦ (congrArg (tau ∘ graph) e).trans h.1)
    (of_list h.2)

theorem exact_iff {U : List (List (V × V))} (ub : Bound G b (Winners U))
    (h : AllCount b U) : tau G = b ↔ Winners U G :=
  ⟨ub.2,fun ⟨_,m,e⟩ ↦ (congrArg tau e).trans (of_list h m)⟩

end Cover
end Count25
