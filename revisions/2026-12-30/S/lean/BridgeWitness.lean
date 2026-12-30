import Coords
import Table1231
import Table1321
namespace Bridge.Coords
open SimpleGraph Count25 Count25.Local Count25.TreeDP Count25.Classify Orb.Matching Bridge.Freq
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

def paired (i j : B) (n : i ≠ j) : A ↪ B where
  toFun a := if a then j else i
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [n,Ne.symm n]

theorem mask_g148 : Survives true (maskOf true [(3,4),(3,5),(4,5)]) :=
  cert (triOK true) (by simp only [Identical,Orb.Matching.tri]; decide)
theorem mask_g196 : Survives true (maskOf true [(2,5),(3,4)]) :=
  cert (oneOK 2 true true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g197 : Survives true (maskOf true [(2,4),(3,5)]) :=
  cert (oneOK 1 true true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g149 : Survives true (maskOf true [(2,4),(2,5),(4,5)]) :=
  cert (twoOK 0 (fun _ => true) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g198 : Survives true (maskOf true [(2,3),(4,5)]) :=
  cert (oneOK 0 true true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g150 : Survives true (maskOf true [(2,3),(2,5),(3,5)]) :=
  cert (twoOK 1 (fun _ => true) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g151 : Survives true (maskOf true [(2,3),(2,4),(3,4)]) :=
  cert (twoOK 2 (fun _ => true) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g199 : Survives true (maskOf true [(1,5),(3,4)]) :=
  cert (oneOK 2 false true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g153 : Survives true (maskOf true [(1,5),(2,4),(5,6)]) :=
  cert (extraOK (paired 2 1 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g154 : Survives true (maskOf true [(1,5),(2,4),(4,6)]) :=
  cert (extraOK (paired 2 1 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g155 : Survives true (maskOf true [(1,5),(2,4),(4,5)]) :=
  cert (twoOK 0 (fun j => decide (j.val = 1)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g156 : Survives true (maskOf true [(1,5),(2,4),(3,6)]) :=
  cert (extraOK (paired 2 1 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g157 : Survives true (maskOf true [(1,5),(2,3),(5,6)]) :=
  cert (extraOK (paired 2 0 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g158 : Survives true (maskOf true [(1,5),(2,3),(4,6)]) :=
  cert (extraOK (paired 2 0 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g159 : Survives true (maskOf true [(1,5),(2,3),(3,6)]) :=
  cert (extraOK (paired 2 0 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g160 : Survives true (maskOf true [(1,5),(2,3),(3,5)]) :=
  cert (twoOK 1 (fun j => decide (j.val = 0)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g201 : Survives true (maskOf true [(1,4),(3,5)]) :=
  cert (oneOK 1 false true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g161 : Survives true (maskOf true [(1,4),(2,5),(5,6)]) :=
  cert (extraOK (paired 1 2 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g162 : Survives true (maskOf true [(1,4),(2,5),(4,6)]) :=
  cert (extraOK (paired 1 2 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g163 : Survives true (maskOf true [(1,4),(2,5),(4,5)]) :=
  cert (twoOK 0 (fun j => decide (j.val = 2)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g164 : Survives true (maskOf true [(1,4),(2,5),(3,6)]) :=
  cert (extraOK (paired 1 2 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g165 : Survives true (maskOf true [(1,4),(2,3),(5,6)]) :=
  cert (extraOK (paired 1 0 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g166 : Survives true (maskOf true [(1,4),(2,3),(4,6)]) :=
  cert (extraOK (paired 1 0 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g167 : Survives true (maskOf true [(1,4),(2,3),(3,6)]) :=
  cert (extraOK (paired 1 0 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g168 : Survives true (maskOf true [(1,4),(2,3),(3,4)]) :=
  cert (twoOK 2 (fun j => decide (j.val = 0)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g169 : Survives true (maskOf true [(1,4),(1,5),(4,5)]) :=
  cert (twoOK 0 (fun _ => false) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g202 : Survives true (maskOf true [(1,3),(4,5)]) :=
  cert (oneOK 0 false true) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g170 : Survives true (maskOf true [(1,3),(2,5),(5,6)]) :=
  cert (extraOK (paired 0 2 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g171 : Survives true (maskOf true [(1,3),(2,5),(4,6)]) :=
  cert (extraOK (paired 0 2 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g172 : Survives true (maskOf true [(1,3),(2,5),(3,6)]) :=
  cert (extraOK (paired 0 2 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g173 : Survives true (maskOf true [(1,3),(2,5),(3,5)]) :=
  cert (twoOK 1 (fun j => decide (j.val = 2)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g174 : Survives true (maskOf true [(1,3),(2,4),(5,6)]) :=
  cert (extraOK (paired 0 1 (by decide)) 2) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g175 : Survives true (maskOf true [(1,3),(2,4),(4,6)]) :=
  cert (extraOK (paired 0 1 (by decide)) 1) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g176 : Survives true (maskOf true [(1,3),(2,4),(3,6)]) :=
  cert (extraOK (paired 0 1 (by decide)) 0) (by simp only [Identical,Orb.Matching.extra]; decide)
theorem mask_g177 : Survives true (maskOf true [(1,3),(2,4),(3,4)]) :=
  cert (twoOK 2 (fun j => decide (j.val = 1)) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g178 : Survives true (maskOf true [(1,3),(1,5),(3,5)]) :=
  cert (twoOK 1 (fun _ => false) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g179 : Survives true (maskOf true [(1,3),(1,4),(3,4)]) :=
  cert (twoOK 2 (fun _ => false) true) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g205 : Survives true (maskOf true [(1,2),(3,4)]) :=
  cert (starOK 2 true) (by simp only [Identical,Orb.Matching.star]; decide)
theorem mask_g204 : Survives true (maskOf true [(1,2),(3,5)]) :=
  cert (starOK 1 true) (by simp only [Identical,Orb.Matching.star]; decide)
theorem mask_g203 : Survives true (maskOf true [(1,2),(4,5)]) :=
  cert (starOK 0 true) (by simp only [Identical,Orb.Matching.star]; decide)
theorem all1231 : ∀ a ∈ cats1231_4, Survives true (maskOf true a.2) :=
  cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g203,[(1,2),(4,5)])) mask_g203 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g204,[(1,2),(3,5)])) mask_g204 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g205,[(1,2),(3,4)])) mask_g205 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g179,[(1,3),(1,4),(3,4)])) mask_g179 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g178,[(1,3),(1,5),(3,5)])) mask_g178 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g177,[(1,3),(2,4),(3,4)])) mask_g177 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g176,[(1,3),(2,4),(3,6)])) mask_g176 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g175,[(1,3),(2,4),(4,6)])) mask_g175 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g174,[(1,3),(2,4),(5,6)])) mask_g174 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g173,[(1,3),(2,5),(3,5)])) mask_g173 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g172,[(1,3),(2,5),(3,6)])) mask_g172 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g171,[(1,3),(2,5),(4,6)])) mask_g171 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g170,[(1,3),(2,5),(5,6)])) mask_g170 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g202,[(1,3),(4,5)])) mask_g202 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g169,[(1,4),(1,5),(4,5)])) mask_g169 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g168,[(1,4),(2,3),(3,4)])) mask_g168 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g167,[(1,4),(2,3),(3,6)])) mask_g167 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g166,[(1,4),(2,3),(4,6)])) mask_g166 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g165,[(1,4),(2,3),(5,6)])) mask_g165 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g164,[(1,4),(2,5),(3,6)])) mask_g164 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g163,[(1,4),(2,5),(4,5)])) mask_g163 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g162,[(1,4),(2,5),(4,6)])) mask_g162 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g161,[(1,4),(2,5),(5,6)])) mask_g161 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g201,[(1,4),(3,5)])) mask_g201 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g160,[(1,5),(2,3),(3,5)])) mask_g160 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g159,[(1,5),(2,3),(3,6)])) mask_g159 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g158,[(1,5),(2,3),(4,6)])) mask_g158 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g157,[(1,5),(2,3),(5,6)])) mask_g157 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g156,[(1,5),(2,4),(3,6)])) mask_g156 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g155,[(1,5),(2,4),(4,5)])) mask_g155 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g154,[(1,5),(2,4),(4,6)])) mask_g154 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g153,[(1,5),(2,4),(5,6)])) mask_g153 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g199,[(1,5),(3,4)])) mask_g199 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g151,[(2,3),(2,4),(3,4)])) mask_g151 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g150,[(2,3),(2,5),(3,5)])) mask_g150 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g198,[(2,3),(4,5)])) mask_g198 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g149,[(2,4),(2,5),(4,5)])) mask_g149 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g197,[(2,4),(3,5)])) mask_g197 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g196,[(2,5),(3,4)])) mask_g196 (
    cons (p := fun a : Entry 6 => Survives true (maskOf true a.2)) (a := (g148,[(3,4),(3,5),(4,5)])) mask_g148 (
    nil))))))))))))))))))))))))))))))))))))))))
theorem mask_g135 : Survives false (maskOf false [(2,3),(2,5),(3,5)]) :=
  cert (twoOK 0 (fun _ => true) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g136 : Survives false (maskOf false [(2,3),(2,5),(3,4)]) :=
  cert (twoOK 0 (fun j => decide (j.val = 1)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g137 : Survives false (maskOf false [(2,3),(2,4),(3,5)]) :=
  cert (twoOK 0 (fun j => decide (j.val = 2)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g138 : Survives false (maskOf false [(2,3),(2,4),(3,4)]) :=
  cert (twoOK 0 (fun _ => false) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g188 : Survives false (maskOf false [(1,5),(2,3)]) :=
  cert (oneOK 0 true false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g189 : Survives false (maskOf false [(1,4),(2,3)]) :=
  cert (oneOK 0 false false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g191 : Survives false (maskOf false [(1,3),(2,5)]) :=
  cert (oneOK 1 true false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g192 : Survives false (maskOf false [(1,3),(2,4)]) :=
  cert (oneOK 1 false false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g139 : Survives false (maskOf false [(1,3),(1,5),(3,5)]) :=
  cert (twoOK 1 (fun _ => true) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g140 : Survives false (maskOf false [(1,3),(1,5),(3,4)]) :=
  cert (twoOK 1 (fun j => decide (j.val = 0)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g141 : Survives false (maskOf false [(1,3),(1,4),(3,5)]) :=
  cert (twoOK 1 (fun j => decide (j.val = 2)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g142 : Survives false (maskOf false [(1,3),(1,4),(3,4)]) :=
  cert (twoOK 1 (fun _ => false) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g194 : Survives false (maskOf false [(1,2),(3,5)]) :=
  cert (oneOK 2 true false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g195 : Survives false (maskOf false [(1,2),(3,4)]) :=
  cert (oneOK 2 false false) (by simp only [Identical,Orb.Matching.one]; decide)
theorem mask_g143 : Survives false (maskOf false [(1,2),(1,5),(2,5)]) :=
  cert (twoOK 2 (fun _ => true) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g144 : Survives false (maskOf false [(1,2),(1,5),(2,4)]) :=
  cert (twoOK 2 (fun j => decide (j.val = 0)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g145 : Survives false (maskOf false [(1,2),(1,4),(2,5)]) :=
  cert (twoOK 2 (fun j => decide (j.val = 1)) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g146 : Survives false (maskOf false [(1,2),(1,4),(2,4)]) :=
  cert (twoOK 2 (fun _ => false) false) (by simp only [Identical,Orb.Matching.two]; decide)
theorem mask_g147 : Survives false (maskOf false [(1,2),(1,3),(2,3)]) :=
  cert (triOK false) (by simp only [Identical,Orb.Matching.tri]; decide)
theorem mask_g193 : Survives false (maskOf false [(1,2),(4,5)]) :=
  cert (starOK 2 false) (by simp only [Identical,Orb.Matching.star]; decide)
theorem mask_g190 : Survives false (maskOf false [(1,3),(4,5)]) :=
  cert (starOK 1 false) (by simp only [Identical,Orb.Matching.star]; decide)
theorem mask_g187 : Survives false (maskOf false [(2,3),(4,5)]) :=
  cert (starOK 0 false) (by simp only [Identical,Orb.Matching.star]; decide)
theorem all1321 : ∀ a ∈ cats1321_4, Survives false (maskOf false a.2) :=
  cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g187,[(2,3),(4,5)])) mask_g187 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g190,[(1,3),(4,5)])) mask_g190 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g193,[(1,2),(4,5)])) mask_g193 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g147,[(1,2),(1,3),(2,3)])) mask_g147 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g146,[(1,2),(1,4),(2,4)])) mask_g146 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g145,[(1,2),(1,4),(2,5)])) mask_g145 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g144,[(1,2),(1,5),(2,4)])) mask_g144 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g143,[(1,2),(1,5),(2,5)])) mask_g143 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g195,[(1,2),(3,4)])) mask_g195 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g194,[(1,2),(3,5)])) mask_g194 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g142,[(1,3),(1,4),(3,4)])) mask_g142 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g141,[(1,3),(1,4),(3,5)])) mask_g141 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g140,[(1,3),(1,5),(3,4)])) mask_g140 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g139,[(1,3),(1,5),(3,5)])) mask_g139 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g192,[(1,3),(2,4)])) mask_g192 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g191,[(1,3),(2,5)])) mask_g191 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g189,[(1,4),(2,3)])) mask_g189 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g188,[(1,5),(2,3)])) mask_g188 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g138,[(2,3),(2,4),(3,4)])) mask_g138 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g137,[(2,3),(2,4),(3,5)])) mask_g137 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g136,[(2,3),(2,5),(3,4)])) mask_g136 (
    cons (p := fun a : Entry 6 => Survives false (maskOf false a.2)) (a := (g135,[(2,3),(2,5),(3,5)])) mask_g135 (
    nil))))))))))))))))))))))
end Bridge.Coords
