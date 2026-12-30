import Frequency
namespace Bridge.Freq
open SimpleGraph Count25 Count25.TreeDP Count25.Classify Count25.Cover
variable {n b c r t : ℕ} {l : V n → ℕ} {U : EdgeList n} {C : List (Entry n)} {W : GraphList n}

theorem cardOf {p : SimpleGraph (V n) → Prop} {A : GraphList n}
    (h : ∀ G, p G ↔ Winners A G) (nd : (A.map graph).Nodup) :
    Nat.card (Subtype p) = A.length := by
  classical
  have e : p = fun G => G ∈ (A.map graph).toFinset := by
    funext G
    rw [show p G = Winners A G from propext (h G)]
    simp [Winners,eq_comm]
  rw [e]
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).trans
    ((List.toFinset_card_of_nodup nd).trans (List.length_map _))

structure Cell (l : V n → ℕ) (r b c t : ℕ) (C : List (Entry n)) (W : GraphList n) : Prop where
  all : ∀ G, Maximal l r G ↔ Winners (C.map Prod.fst) G
  count : Nat.card (Subtype (Maximal l r)) = c
  bound : ∀ G, Legal l r G → tau G ≤ b
  best : ∀ G, (Maximal l r G ∧ tau G = b) ↔ Winners W G
  ties : Nat.card {G // Maximal l r G ∧ tau G = b} = t
  attained : ∃ G, Maximal l r G ∧ tau G = b

theorem finish (q : Quality l r U C) (top : Tops l r (C.map Prod.fst))
    (upper : ∀ G, Layered G 0 l → G.CliqueFree r → Bound G b (Winners W))
    (scores : AllCount b W) (m : W.Sublist (C.map Prod.fst))
    (ne : W ≠ []) (ec : C.length = c) (et : W.length = t) : Cell l r b c t C W := by
  obtain ⟨all,nd⟩ := cover q top
  have best (G) : (Maximal l r G ∧ tau G = b) ↔ Winners W G :=
    ⟨fun ⟨x,h⟩ => (upper _ x.1.1 x.1.2).2 h,
      fun ⟨E,e,h⟩ => ⟨(all _).mpr ⟨E,m.subset e,h⟩,
        (congrArg tau h).trans (of_list scores e)⟩⟩
  obtain ⟨E,e⟩ := List.exists_mem_of_ne_nil W ne
  exact ⟨all,(cardOf all nd).trans ((List.length_map _).trans ec),
    fun G a => (upper G a.1 a.2).1,best,(cardOf best (nd.sublist (m.map graph))).trans et,
    graph E,(best _).mpr ⟨E,e,rfl⟩⟩

theorem mkQuality (h : ∀ a ∈ C, Sound l r U a)
    (p : C.Pairwise Apart) (o : ∀ e ∈ U, e.1 ≠ e.2) : Quality l r U C := ⟨h,p,o⟩
theorem cons {α : Type} {p : α → Prop} {a : α} {L : List α}
    (x : p a) (y : ∀ b ∈ L, p b) : ∀ b ∈ a :: L, p b :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ x) (y _)

theorem nil {α : Type} {p : α → Prop} : ∀ b ∈ ([] : List α), p b :=
  fun _ h => (List.not_mem_nil h).elim
end Bridge.Freq

namespace Bridge.Freq
open Count25.Classify
theorem relax {n r t : ℕ} {l : V n → ℕ} {U : EdgeList n} {C : List (Entry n)}
    (h : r ≤ t) (q : Quality l r U C) : Quality l t U C :=
  ⟨fun a m => let p := q.1 a m; ⟨⟨p.1.1,p.1.2.mono h⟩,p.2⟩,q.2⟩
end Bridge.Freq
