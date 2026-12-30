import LinkResult
open G32Address G32.Cost Steps32 Count25
namespace Link32

/-- On 131 bit 5 is internal in one order and terminal in the other. -/
theorem different :
    ¬(G32Address.graph [2,0] (List.ofFn probe.2)).Adj 2 3 ∧
      (boardG [2,0] probe.2).Adj 2 3 ∧
      (G32Address.graph [2,0] (List.ofFn probe.2)).Adj 1 4 ∧
      ¬(boardG [2,0] probe.2).Adj 1 4 := by
  unfold boardG
  exact ⟨by decide,by decide,by decide,by decide⟩

/-- 1131 adds a leading bridge. Use d=3 in the manuscript domain. -/
def sample (j : ℕ) : Address 2 := (((1,1),fun _ => 0),fun i => if i.val = j then 0 else 1)
def testValue (b : Address 2) := ((one b 3 5).val.z.result.map Prod.snd)

#guard testValue (sample 6) == some 40
#guard testValue (sample 7) == some 45
#guard (scan 0 3 4).val.1 == 1
#guard (scan 0 3 4).val.2.length == 1

theorem explicit (w d r : ℕ) :
    let W := 4*w+2
    (scan w d r).ops ≤ count w * (6060*(2^W*W^2 + W^3)) := by
  intro W
  refine (total w d r).trans (Nat.mul_le_mul_left _ ?_)
  unfold allowance G32Algo.unitBudget
  have c : W.choose 2 ≤ W^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have t : w+1+1 ≤ W := by unfold W; omega
  have b := (powers W (by omega)).1
  have j := Nat.mul_le_mul (show W.choose 2+(w+1)+1 ≤ 2*W^2 by omega) t
  rw [mul_assoc,← pow_succ,show (2:ℕ)+1=3 from rfl] at j
  change 2020*(2^W*W^2 + W^3 + (W.choose 2+(w+1)+1)*(w+1+1)) ≤ _
  omega
end Link32

namespace Link32
theorem paired_sample : Paired (sample 6) (sample 7) := by
  refine ⟨rfl,?_⟩
  unfold Match
  ext i j
  have h : ∀ i j : Ix [0,2,0],
      (G32Address.graph [0,2,0] (List.ofFn (sample 6).2)).Adj i j ↔
      (boardG [0,2,0] (sample 7).2).Adj
        (number [0,2,0] (show [0,2,0].sum = 2 by rfl) i)
        (number [0,2,0] (show [0,2,0].sum = 2 by rfl) j) := by
    unfold boardG
    decide
  exact h i j
end Link32
