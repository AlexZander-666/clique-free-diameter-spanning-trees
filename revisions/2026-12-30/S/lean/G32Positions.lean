import G32Map
open Count25 G32.Cost
namespace G32Address

theorem row_nd (k a : ℕ) : (row k a).Nodup :=
  List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range

theorem tri_nd (k a : ℕ) : (tri k a).Nodup := by
  induction a with
  | zero => exact List.nodup_nil
  | succ a ih =>
    rw [tri,List.nodup_append]
    refine ⟨ih,List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) (row_nd _ _),?_⟩
    rintro ⟨x,y⟩ h _ m rfl
    obtain ⟨z,_,eq⟩ := List.mem_map.mp m
    have u := ((tri_spec _ _ _ _).mp h).2.2.2
    have e := (Prod.mk.inj eq).2
    rw [← e] at u; exact Nat.not_succ_le_self _ u

theorem edge_sound {k a : ℕ} {L : List ℕ} {x y : Point}
    (m : (x,y) ∈ edges k a L) :
    x ∈ row k a ++ tailPts (k+1) L ∧ y ∈ tailPts (k+1) L ∧
    k < y.1 ∧ y.1 ≤ x.1 + 1 ∧ (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) := by
  induction L generalizing k a with
  | nil => contradiction
  | cons b L ih =>
    rw [edges,List.mem_append,List.mem_append,List.mem_product,tri_spec] at m
    rw [tailPts]
    rcases m with ((⟨u,v⟩|⟨u,v,w,z⟩)|t)
    · have q := (row_mem.mp u).1
      have r := (row_mem.mp v).1
      exact ⟨List.mem_append_left _ u,List.mem_append_left _ v,by omega,by omega,.inl (by omega)⟩
    · have i : x ∈ row (k+1) b := row_mem.mpr ⟨u,by omega⟩
      have j : y ∈ row (k+1) b := row_mem.mpr ⟨v,z⟩
      exact ⟨List.mem_append_right _ (List.mem_append_left _ i),List.mem_append_left _ j,
        by omega,by omega,.inr ⟨u.trans v.symm,w⟩⟩
    · obtain ⟨u,v,w,z,t⟩ := ih t
      exact ⟨List.mem_append_right _ u,List.mem_append_right _ v,by omega,z,t⟩

theorem edge_nd (k a : ℕ) (L : List ℕ) : (edges k a L).Nodup := by
  induction L generalizing k a with
  | nil => exact List.nodup_nil
  | cons b L ih =>
    rw [edges,List.nodup_append,List.nodup_append]
    refine ⟨⟨(row_nd _ _).product (row_nd _ _),tri_nd _ _,?_⟩,ih _ _,?_⟩
    · rintro ⟨x,y⟩ h _ m rfl
      have u := (row_mem.mp (List.mem_product.mp h).1).1
      have v := ((tri_spec _ _ _ _).mp m).1
      omega
    · rintro ⟨x,y⟩ h _ m rfl
      have u := (edge_sound m).2.2.1
      rcases List.mem_append.mp h with v|v
      · have := (row_mem.mp (List.mem_product.mp v).2).1; omega
      · have := ((tri_spec _ _ _ _).mp v).2.1; omega

theorem bit_at {L : List ℕ} {B : Bits} (n : B.length = (edges 0 0 L).length)
    (i j : Ix L) (t : ℕ) (m : t < B.length)
    (e : (edges 0 0 L)[t]'(m.trans_eq n) = (xy L i,xy L j)) :
    (graph L B).Adj i j ↔ B[t] = 1 := by
  let E := edges 0 0 L
  have u : (xy L i,xy L j) ∈ E := e ▸ List.getElem_mem (l := E) (m.trans_eq n)
  have a := (edge_sound u).2.2.2.2
  have z : i ≠ j := by intro h; subst j; omega
  have back : ¬hit L B j i := by
    intro h
    obtain ⟨k,hk,v⟩ := List.getElem_of_mem h
    rw [List.getElem_zip] at v
    have q := (Prod.mk.inj v).1
    have b := (edge_sound (q ▸ List.getElem_mem (l := E)
      (show k < E.length by rw [List.length_zip] at hk; exact (lt_min_iff.mp hk).1))).2.2.2.2
    omega
  change i ≠ j ∧ (hit L B i j ∨ hit L B j i) ↔ _
  rw [and_iff_right z,or_iff_left back]
  constructor
  · intro h
    obtain ⟨k,_,v⟩ := List.getElem_of_mem h
    rw [List.getElem_zip] at v
    obtain ⟨a,b⟩ := Prod.mk.inj v
    obtain rfl := (edge_nd _ _ _).getElem_inj_iff.mp (a.trans e.symm)
    exact b
  · intro h
    have mt : t < (E.zip B).length := by rw [List.length_zip]; exact lt_min (m.trans_eq n) m
    have f := List.getElem_mem (l := E.zip B) mt
    rw [List.getElem_zip,show E[t] = _ from e,h] at f
    exact f
end G32Address
