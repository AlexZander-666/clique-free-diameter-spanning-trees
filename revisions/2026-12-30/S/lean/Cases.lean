import Select
import Count25.Explicit
import Costs
open Count25 Count25.TreeDP G32Algo
namespace Trees32
variable {n : ℕ}

abbrev Ed (n : ℕ) := List (V n × V n)
abbrev Row (n : ℕ) := Ed n × Ed n × ℕ

def valid (l : V n → ℕ) (p : Row n) : Prop :=
  Explicit.band l p.1 = p.2.1 ∧ fresh p.2.1 = true ∧ tau (graph p.2.1) = p.2.2

def verified (l : V n → ℕ) : List (Row n) → Prop
  | [] => True
  | p::ps => valid l p ∧ verified l ps

theorem rowSound (l : V n → ℕ) (xs : List (Row n)) (h : verified l xs)
    (x : Row n) (hx : x ∈ xs) :
    Explicit.band l x.1 = x.2.1 ∧ fresh x.2.1 = true ∧
    tau (graph x.2.1) = x.2.2 ∧ choose n x.2.1 id = x.2.2 ∧
    ∀ r, minor (lap id x.2.1) r = (x.2.2 : ℤ) := by
  have v : valid l x := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [verified] at h
      rcases List.mem_cons.mp hx with rfl|hin
      · exact h.1
      · exact ih h.2 hin
  obtain ⟨e,f,s⟩ := v
  exact ⟨e,f,s,(sameScore 0 _ f).1.trans s,fun r => by rw [matrixTree _ _ f,s]⟩

def entries (xs : List (Row n)) := xs.map (fun p => p.2.1)
def topRows (xs : List (Row n)) (b : ℕ) := xs.filter fun p => p.2.2 == b

def cell (l : V n → ℕ) (xs : List (Row n)) (b c t : ℕ) (W : List (Ed n)) : Prop :=
  verified l xs ∧ (xs.map Prod.fst).Nodup ∧ (entries xs).Nodup ∧ xs.length = c ∧
  (∀ p ∈ xs, p.2.2 ≤ b) ∧ entries (topRows xs b) = W ∧ W.length = t ∧ 0 < t

noncomputable def detScore (r : V n) (E : Ed n) := (minor (lap id E) r).toNat

theorem cellPass {l : V n → ℕ} {xs : List (Row n)} {b c t : ℕ} {W : List (Ed n)}
    (h : cell l xs b c t W) (r : V n) :
    let s := scorePass (detScore r) (entries xs)
    s.b = (b : ℤ) ∧ s.count = c ∧ s.ties = W.toFinset ∧ s.ties.card = t := by
  obtain ⟨ok,_,nd,len,bd,win,sz,pos⟩ := h
  have score (p) (hp : p ∈ xs) : detScore r p.2.1 = p.2.2 := by
    rw [detScore,(rowSound _ _ ok p hp).2.2.2.2 r,Int.toNat_natCast]
  have mem (E) : E ∈ W ↔ E ∈ entries xs ∧ detScore r E = b := by
    rw [← win,entries,entries,topRows,List.mem_map,List.mem_map]
    simp only [List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨p,⟨hp,e⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,(score p hp).trans e⟩
    · rintro ⟨⟨p,hp,rfl⟩,e⟩
      exact ⟨p,⟨hp,(score p hp).symm.trans e⟩,rfl⟩
  let s := scorePass (detScore r) (entries xs)
  obtain ⟨num,mx,ties⟩ := passSpec (detScore r) (entries xs)
  have best : s.b = (b : ℤ) := by
    apply le_antisymm
    · apply (mx _).mpr
      refine ⟨by omega,?_⟩
      intro E he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      rw [score _ hp]
      exact_mod_cast bd p hp
    · obtain ⟨E,he⟩ := List.length_pos_iff_exists_mem.mp (show 0 < W.length by omega)
      obtain ⟨hx,e⟩ := (mem E).mp he
      rw [← e]
      exact ((mx s.b).mp le_rfl).2 _ hx
  have eq : s.ties = W.toFinset := by
    ext E
    rw [List.mem_toFinset,mem]
    change _ ∈ (scorePass (detScore r) (entries xs)).ties ↔ _
    rw [ties,show (scorePass (detScore r) (entries xs)).b = (b : ℤ) from best]
    simp
  have wnodup : W.Nodup := by
    rw [← win]
    exact nd.sublist (List.filter_sublist.map _)
  refine ⟨best,num.trans (by simpa [entries] using len),eq,?_⟩
  exact (congrArg Finset.card eq).trans ((List.toFinset_card_of_nodup wnodup).trans sz)
end Trees32
