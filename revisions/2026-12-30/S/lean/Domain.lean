import Labels32

/-! The two constraint families live on the same ordered band as Explicit.band.
    Only vertex subsets of the required size enter the clique family. -/
open Count25 Count25.TreeDP Trees32 SimpleGraph G32.Hit
namespace G32Cover
variable {n : ℕ}
abbrev Del (n : ℕ) := Finset (V n × V n)
abbrev Lv (n : ℕ) := V n → ℕ
abbrev NetG (n : ℕ) := SimpleGraph (V n)
def Root (l : Lv n) := l 0 = 0 ∧ (∀ v, l v = 0 → 0 = v) ∧
  ∀ u v, l u < l v → u < v

def Fits (l : Lv n) (e : V n × V n) : Prop :=
  e.1 < e.2 ∧ l e.1 ≤ l e.2 + 1 ∧ l e.2 ≤ l e.1 + 1
instance fitsDec (l : Lv n) (e : V n × V n) : Decidable (Fits l e) := by
  unfold Fits
  infer_instance

def pairs (S : List (V n)) : Ed n :=
  S.flatMap fun u => (S.filter (fun v => decide (u < v))).map (u,·)

def blocks (l : Lv n) (r : ℕ) : List (Ed n) :=
  (((List.finRange (n+1)).sublistsLen r).map pairs).filter
    fun B => B.all fun e => decide (Fits l e)

def incoming (l : Lv n) : List (Ed n) :=
  ((List.finRange (n+1)).filter fun v => decide (0 < l v)).map fun v =>
    ((List.finRange (n+1)).filter fun u => decide (l u + 1 = l v)).map (·,v)

def clauses (l : Lv n) (r : ℕ) := (blocks l r).map List.toFinset
def needs (l : Lv n) := (incoming l).map List.toFinset
def surviving (l : Lv n) (r : ℕ) (F : Del n) :=
  F ∈ solve (clauses l r) ∧ prevOK (needs l) F

def Legal (l : Lv n) (r : ℕ) (G : NetG n) := Layered G 0 l ∧ G.CliqueFree r
def MaximalGraph (l : Lv n) (r : ℕ) (G : NetG n) :=
  Legal l r G ∧ ∀ H, Legal l r H → G ≤ H → G = H
def piece (l : Lv n) (D : Ed n) := graph (Explicit.band l D)

variable {l : Lv n} {r : ℕ} {D E : Ed n} {u v : V n}

theorem mem_pairs {S : List (V n)} :
    (u,v) ∈ pairs S ↔ u ∈ S ∧ v ∈ S ∧ u < v := by
  simp [pairs]

theorem mem_band :
    (u,v) ∈ Explicit.band l D ↔ Fits l (u,v) ∧ (u,v) ∉ D := by
  simp [Explicit.band,Fits,and_assoc]

theorem adj (lt : u < v) :
    (piece l D).Adj u v ↔ Fits l (u,v) ∧ (u,v) ∉ D := by
  rw [← mem_band]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,e⟩ := Count25.Cover.occurs h
    rcases (edge_adj _ _ _ _).mp e with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact m
    · exact (lt.asymm (mem_band.mp m).1.1).elim
  · intro m
    exact Count25.Cover.has m ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,lt.ne⟩)

theorem clique :
    (piece l D).CliqueFree r ↔ hits (clauses l r) D.toFinset := by
  constructor
  · intro hf B hb
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hb
    obtain ⟨m,ok⟩ := List.mem_filter.mp hL
    obtain ⟨S,s,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,k⟩ := List.mem_sublistsLen.mp s
    by_contra no
    apply hf S.toFinset
    refine ⟨?_,(List.toFinset_card_of_nodup ((List.nodup_finRange _).sublist t)).trans k⟩
    have f (a b : V n) (ha : a ∈ S) (hb : b ∈ S) (lt : a < b) : (piece l D).Adj a b := by
      have p := mem_pairs.mpr ⟨ha,hb,lt⟩
      exact (adj lt).mpr ⟨of_decide_eq_true (List.all_eq_true.mp ok _ p),
        fun h => no ⟨_,List.mem_toFinset.mpr p,List.mem_toFinset.mpr h⟩⟩
    intro a ha b hb ne
    have x := List.mem_toFinset.mp ha
    have y := List.mem_toFinset.mp hb
    exact (lt_or_gt_of_ne ne).elim (f a b x y) (fun lt => (f b a y x lt).symm)
  · intro hit S hS
    let t := (List.finRange (n+1)).filter fun x => decide (x ∈ S)
    have mem (a : V n) : a ∈ t ↔ a ∈ S := by simp [t]
    have eq : t.toFinset = S := Finset.ext fun a => List.mem_toFinset.trans (mem a)
    have sz : t.length = r :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm.trans
        ((congrArg Finset.card eq).trans hS.card_eq)
    have both (a b : V n) (p : (a,b) ∈ pairs t) : Fits l (a,b) ∧ (a,b) ∉ D := by
      obtain ⟨x,y,z⟩ := mem_pairs.mp p
      exact (adj z).mp (hS.isClique ((mem a).mp x) ((mem b).mp y) z.ne)
    have block : pairs t ∈ blocks l r := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t,List.mem_sublistsLen.mpr
        ⟨List.filter_sublist,sz⟩,rfl⟩,List.all_eq_true.mpr ?_⟩
      rintro ⟨a,b⟩ p
      exact decide_eq_true (both a b p).1
    obtain ⟨⟨a,b⟩,p,d⟩ := hit _ (List.mem_map.mpr ⟨_,block,rfl⟩)
    exact (both a b (List.mem_toFinset.mp p)).2 (List.mem_toFinset.mp d)

theorem layers (hl : Root l) :
    Layered (piece l D) 0 l ↔ prevOK (needs l) D.toFinset := by
  constructor
  · intro h I i
    obtain ⟨L,m,rfl⟩ := List.mem_map.mp i
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,x,y⟩ := h.prev b (of_decide_eq_true (List.mem_filter.mp hb).2)
    have lt := hl.2.2 a b (by omega)
    exact ⟨(a,b),List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true y⟩,rfl⟩),
      fun d => ((adj lt).mp x).2 (List.mem_toFinset.mp d)⟩
  · intro h
    refine ⟨hl.1,hl.2.1,?_,?_⟩
    · intro a b e
      rcases lt_or_gt_of_ne e.ne with lt|gt
      · exact ((adj lt).mp e).1.2.2
      · exact ((adj gt).mp e.symm).1.2.1
    · intro b hb
      have m : ((List.finRange (n+1)).filter fun a => decide (l a + 1 = l b)).map
          (·,b) ∈ incoming l := List.mem_map.mpr ⟨b,List.mem_filter.mpr
            ⟨List.mem_finRange _,decide_eq_true hb⟩,rfl⟩
      obtain ⟨e,i,d⟩ := h _ (List.mem_map.mpr ⟨_,m,rfl⟩)
      obtain ⟨a,y,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp i)
      have k : l a + 1 = l b := of_decide_eq_true (List.mem_filter.mp y).2
      have lt := hl.2.2 a b (by omega)
      exact ⟨a,(adj lt).mpr ⟨⟨lt,show l a ≤ l b + 1 by omega,k.ge⟩,
        fun z => d (List.mem_toFinset.mpr z)⟩,k⟩

theorem legal (hl : Root l) :
    Legal l r (piece l D) ↔ hits (clauses l r) D.toFinset ∧ prevOK (needs l) D.toFinset := by
  rw [Legal,layers hl,clique,and_comm]

theorem reversed (ok : ∀ e ∈ E, Fits l e) (h : piece l D ≤ piece l E) :
    E.toFinset ⊆ D.toFinset := by
  rintro ⟨a,b⟩ m
  have x := List.mem_toFinset.mp m
  have f := ok _ x
  by_contra no
  exact ((adj f.1).mp (h ((adj f.1).mpr ⟨f,fun y => no (List.mem_toFinset.mpr y)⟩))).2 x

theorem same (l : Lv n) (h : D.toFinset = E.toFinset) :
    Explicit.band l D = Explicit.band l E := by
  have m (e) : e ∈ D ↔ e ∈ E := by
    rw [← List.mem_toFinset,h,List.mem_toFinset]
  simp only [Explicit.band,m]

end G32Cover
