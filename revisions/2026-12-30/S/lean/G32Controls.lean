import G32Positions
open G32.Cost Count25 Count25.Rule
namespace G32Address
/-- The shape 1121 has one forced prefix and five internal band bits.
    For w=1 the address has room for seven bits. -/
def probe (bridge firstEdge pad : Fin 2) : Address 1 :=
  (((1,1),fun _ => 0),fun i => if i.val = 0 then bridge else
    if i.val = 1 then firstEdge else if i.val = 6 then pad else 1)

theorem six_bits : used (first (probe 1 1 0)) (shape (probe 1 1 0)) = 6 ∧
    edgeCap 1 = 7 := ⟨rfl,rfl⟩

theorem duplicate : probe 1 1 0 ≠ probe 1 1 1 ∧
    decode (probe 1 1 0) = decode (probe 1 1 1) ∧
    (decode (probe 1 1 0)).isSome = true := by
  refine ⟨?_,rfl,rfl⟩
  intro e
  have u := congrArg (fun a : Address 1 => a.2 ⟨6,by decide⟩) e
  exact (show (0 : Fin 2) ≠ 1 by decide) u

theorem no_bridge : decode (probe 0 1 0) = none := rfl
theorem no_parent : decode (probe 1 0 0) = none := rfl

/-- Equal excess and identical band bits do not fix a gap. -/
theorem two_gaps : parse 0 [2] = [([1,0],false),([1],false)] ∧
    parse 0 [3] = [([1,0],true),([1],false)] ∧
    parse 0 [1] = [([1,1],false)] ∧ parse 0 [0] = [([2],false)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem no_wide_mark : parse 0 [] = [([1],false)] ∧
    parse 2 [] = [([1,0],true)] := ⟨rfl,rfl⟩

theorem path_control : decode (pathAddr 0) = some ([],fun _ => true) := by
  rw [path_only]; rfl
end G32Address
