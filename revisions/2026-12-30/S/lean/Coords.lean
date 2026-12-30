import Cells
import Four
namespace Bridge.Coords
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
open SimpleGraph Count25 Count25.Local Count25.TreeDP Count25.Classify Count25.Cover Orb.Matching
open Bridge.Freq
abbrev Edge := Fin 7 × Fin 7
def bandList (f : Bool) := if f then full1231 else full1321
def levels (f : Bool) := if f then l1231 else l1321
def aa (f : Bool) : Edge := if f then (1,2) else (4,5)
def bb (f : Bool) (k : B) : Edge :=
  if f then ([(4,5),(3,5),(3,4)] : List Edge).get k
  else ([(2,3),(1,3),(1,2)] : List Edge).get k
def ab (f : Bool) (a : A) (k : B) : Edge :=
  if f then (if a then 2 else 1,⟨k.val+3,by omega⟩)
  else (⟨k.val+1,by omega⟩,if a then 5 else 4)
def br (f : Bool) (k : B) : Edge :=
  if f then (⟨k.val+3,by omega⟩,6) else (0,⟨k.val+1,by omega⟩)
def la (f : Bool) (a : A) : Edge := if f then (0,if a then 2 else 1) else (if a then 5 else 4,6)

abbrev Range (f : Bool) (e : Edge) :=
  e = aa f ∨ (∃ k, e = bb f k) ∨ (∃ a k, e = ab f a k) ∨
  (∃ k, e = br f k) ∨ ∃ a, e = la f a

theorem total (f : Bool) : ∀ e ∈ bandList f, Range f e := by
  cases f <;> decide

theorem inside (f : Bool) :
    (aa f ∈ bandList f ∧ (∀ k, bb f k ∈ bandList f) ∧ (∀ a k, ab f a k ∈ bandList f) ∧
    (∀ k, br f k ∈ bandList f) ∧ (∀ a, la f a ∈ bandList f)) ∧
    (∀ e ∈ bandList f, e.1 ≠ e.2) := by cases f <;> decide

abbrev pack (f : Bool) (p : Edge → Prop) : Full :=
  (⟨p (aa f),fun k => p (bb f k),fun a k => p (ab f a k),fun k => p (br f k)⟩,fun a => p (la f a))

theorem same (f : Bool) (p q : Edge → Prop) :
    pack f p = pack f q ↔ ∀ e ∈ bandList f, p e ↔ q e := by
  constructor
  · intro eq e m
    rcases total f e m with rfl|⟨k,rfl⟩|⟨a,k,rfl⟩|⟨k,rfl⟩|⟨a,rfl⟩
    · exact iff_of_eq (congrArg (fun x : Full => x.1.aa) eq)
    · exact iff_of_eq (congrArg (fun x : Full => x.1.bb k) eq)
    · exact iff_of_eq (congrArg (fun x : Full => x.1.ab a k) eq)
    · exact iff_of_eq (congrArg (fun x : Full => x.1.tail k) eq)
    · exact iff_of_eq (congrArg (fun x : Full => x.2 a) eq)
  · intro h
    obtain ⟨⟨a,b,c,d,e⟩,_⟩ := inside f
    exact Prod.ext (Del.ext (propext (h _ a)) (funext fun k => propext (h _ (b k)))
      (funext fun i => funext fun k => propext (h _ (c i k))) (funext fun k => propext (h _ (d k))))
      (funext fun i => propext (h _ (e i)))

def read (f : Bool) (G : SimpleGraph (Fin 7)) := pack f fun e => ¬ G.Adj e.1 e.2
abbrev maskOf (f : Bool) (D : EdgeList 6) := pack f (· ∈ D)

theorem decodeList (f : Bool) {a : Entry 6} (h : Sound (levels f) 4 (bandList f) a) :
    read f (graph a.1) = maskOf f a.2 := by
  refine (same f (fun e => ¬ (graph a.1).Adj e.1 e.2) (· ∈ a.2)).mpr ?_
  intro e m
  exact ⟨fun ne => by_contra fun u => ne (h.2.2 e m ((inside f).2 e m) u),
    fun t => (h.2.1 e t).2⟩

theorem bounded (f : Bool) (G : SimpleGraph (Fin 7)) (h : Layered G 0 (levels f)) :
    G ≤ graph (bandList f) := by
  cases f
  · exact band_1321 G h
  · exact band_1231 G h

theorem faithful (f : Bool) {G H : SimpleGraph (Fin 7)} (g : Layered G 0 (levels f))
    (h : Layered H 0 (levels f)) (eq : read f G = read f H) : G = H := by
  have p := (same f (fun e => ¬ G.Adj e.1 e.2) (fun e => ¬ H.Adj e.1 e.2)).mp eq
  have sub (X Y : SimpleGraph (Fin 7)) (x : Layered X 0 (levels f))
      (v : ∀ e ∈ bandList f, ¬X.Adj e.1 e.2 ↔ ¬Y.Adj e.1 e.2) : X ≤ Y := by
    intro u w k
    obtain ⟨e,m,a⟩ := occurs (bounded f X x k)
    have t := of_not_not ((v e m).mpr.mt (not_not.mpr (pull_adj a k)))
    rcases (edge_adj ..).mp a with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact t
    · exact t.symm
  exact le_antisymm (sub G H g p) (sub H G h (fun _ m => (p _ m).symm))

abbrev Identical (F : Full) (D : Del) :=
  (F.1.aa ↔ D.aa) ∧ (∀ k, F.1.bb k ↔ D.bb k) ∧ (∀ a k, F.1.ab a k ↔ D.ab a k) ∧
  (∀ k, F.1.tail k ↔ D.tail k) ∧ (∀ i, ¬ F.2 i)

theorem cert {F : Full} {D : Del} {f : Bool} (h : Candidate f D)
    (m : Identical F D) : Survives f F :=
  have e : F = complete D :=
    Prod.ext (Del.ext (propext m.1) (funext fun k => propext (m.2.1 k))
      (funext fun a => funext fun k => propext (m.2.2.1 a k))
      (funext fun k => propext (m.2.2.2.1 k)))
      (funext fun i => propext (iff_false_intro (m.2.2.2.2 i)))
  e.symm ▸ (restore f (complete D)).mpr ⟨h,rfl⟩
end Bridge.Coords
