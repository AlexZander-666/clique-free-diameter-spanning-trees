import Controls
import Table12221
import Table1221

namespace Bridge.Page
open SimpleGraph Count25 Count25.Local Count25.Classify Count25.TreeDP Count25.Cover
open Bridge.Freq

theorem four (G : SimpleGraph (Fin 7)) :
    (Freq.Maximal l1231 4 G ∧ tau G = 576 ↔
      Winners (Explicit.choices l1231 [[(1,2),(4,5)],[(1,2),(3,5)],[(1,2),(3,4)]]) G) ∧
    (Freq.Maximal l1321 4 G ∧ tau G = 576 ↔
      Winners (Explicit.choices l1321 [[(2,3),(4,5)],[(1,3),(4,5)],[(1,2),(4,5)]]) G) :=
  ⟨by rw [← Explicit.d3r4_left]; exact cell1231_4.best G,
   by rw [← Explicit.d3r4_right]; exact cell1321_4.best G⟩

theorem five (G : SimpleGraph (Fin 7)) :
    (Freq.Maximal l1231 5 G ∧ tau G = 864 ↔
      Winners (Explicit.choices l1231 [[(4,5)],[(3,5)],[(3,4)],[(1,2)]]) G) ∧
    (Freq.Maximal l1321 5 G ∧ tau G = 864 ↔
      Winners (Explicit.choices l1321 [[(4,5)],[(2,3)],[(1,3)],[(1,2)]]) G) :=
  ⟨by rw [← Explicit.d3r5_left]; exact cell1231_5.best G,
   by rw [← Explicit.d3r5_right]; exact cell1321_5.best G⟩

theorem six {r : ℕ} (hr : 6 ≤ r) (G : SimpleGraph (Fin 7)) :
    (Freq.Maximal l1231 r G ∧ tau G = 1296 ↔ Winners (Explicit.choices l1231 [[]]) G) ∧
    (Freq.Maximal l1321 r G ∧ tau G = 1296 ↔ Winners (Explicit.choices l1321 [[]]) G) :=
  ⟨by rw [← Explicit.full_left]; exact (cell1231_6 hr).best G,
   by rw [← Explicit.full_right]; exact (cell1321_6 hr).best G⟩

theorem long (G : SimpleGraph (Fin 8)) :
    (Freq.Maximal l12221 4 G ∧ tau G = 800 ↔
      Winners (Explicit.choices l12221 [[(3,4)]]) G) ∧
    (Freq.Maximal l12221 5 G ∧ tau G = 1200 ↔ Winners (Explicit.choices l12221 [[]]) G) :=
  ⟨by rw [← Explicit.long4_list]; exact cell12221_4.best G,
   by rw [← Explicit.long5_list]; exact (cell12221_5 le_rfl).best G⟩

/-- The two finite comparisons use the stated three parts of the core. -/
abbrev Parts {n : ℕ} (E : EdgeList n) (part : Fin (n+1) → ℕ) :=
  ∀ i j, i < j → ((i,j) ∈ E ↔
    (if i = 0 then j ≠ Fin.last n ∧ part j ≠ 2
     else if j = Fin.last n then part i = 2 else part i ≠ part j))

theorem overlap :
    (Parts g034 (fun i => ([0,1,3,2,2,0] : List ℕ).get i) ∧
     Freq.Maximal l1221 4 (graph g034) ∧ tau (graph g034) = 5*4*3) ∧
    (Parts g187 (fun i => ([0,3,1,1,2,2,0] : List ℕ).get i) ∧
     Freq.Maximal l1321 4 (graph g187) ∧ tau (graph g187) = 6*6*4^2) :=
  ⟨⟨by decide,(cell1221_4.best _).mpr ⟨g034,by decide,rfl⟩⟩,
   ⟨by decide,(cell1321_4.best _).mpr ⟨g187,by decide,rfl⟩⟩⟩
end Bridge.Page
