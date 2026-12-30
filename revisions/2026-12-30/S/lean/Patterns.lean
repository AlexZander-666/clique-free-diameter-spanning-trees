import Tile
namespace Bridge
open Count25 Count25.Classify Count25.Local
def tA : Tile 2 := ⟨fun i => if i = 1 then 1 else 0, fun _ => false⟩
def tAA (u v : Bool) : Tile 3 :=
  ⟨fun i => if i = 1 ∨ i = 2 then 1 else 0,fun i => if i = 1 then u else if i = 2 then v else false⟩
def tAAA (m : Bool) : Tile 4 :=
  ⟨fun i => if 1 ≤ i ∧ i ≤ 3 then 1 else 0,fun i => if i = 2 then m else false⟩
def tMix (rev u v : Bool) : Tile 3 :=
  ⟨fun i => if i = (if rev then 2 else 1) then 1 else
    if i = (if rev then 1 else 2) then 2 else 0,
   fun i => if i = (if rev then 2 else 1) then u else
    if i = (if rev then 1 else 2) then v else false⟩
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
theorem map004 : Maps g004 tA :=
  certifyMap l121 (fun i => ([0,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map034 : Maps g034 (tAA false true) :=
  certifyMap l1221 (fun i => ([0,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map042 : Maps g042 (tAA true false) :=
  certifyMap l1221 (fun i => ([0,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map061 : Maps g061 (tAA false false) :=
  certifyMap l1221 (fun i => ([0,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map252 : Maps g252 (tAAA true) :=
  certifyMap l12221 (fun i => ([0,0,1,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map255 : Maps g255 (tAAA false) :=
  certifyMap l12221 (fun i => ([0,0,1,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map203 : Maps g203 (tMix false true true) :=
  certifyMap l1231 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map204 : Maps g204 (tMix false true true) :=
  certifyMap l1231 (fun i => ([0,0,1,0,2,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map205 : Maps g205 (tMix false true true) :=
  certifyMap l1231 (fun i => ([0,0,1,0,1,2,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map242 : Maps g242 (tMix false false true) :=
  certifyMap l1231 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map243 : Maps g243 (tMix false false true) :=
  certifyMap l1231 (fun i => ([0,0,1,0,2,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map244 : Maps g244 (tMix false false true) :=
  certifyMap l1231 (fun i => ([0,0,1,0,1,2,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map251 : Maps g251 (tMix false true false) :=
  certifyMap l1231 (fun i => ([0,0,1,0,1,2,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map254 : Maps g254 (tMix false false false) :=
  certifyMap l1231 (fun i => ([0,0,1,0,1,2,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map187 : Maps g187 (tMix true true true) :=
  certifyMap l1321 (fun i => ([0,2,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map190 : Maps g190 (tMix true true true) :=
  certifyMap l1321 (fun i => ([0,0,2,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map193 : Maps g193 (tMix true true true) :=
  certifyMap l1321 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map237 : Maps g237 (tMix true false true) :=
  certifyMap l1321 (fun i => ([0,2,0,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map240 : Maps g240 (tMix true false true) :=
  certifyMap l1321 (fun i => ([0,0,2,1,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map241 : Maps g241 (tMix true false true) :=
  certifyMap l1321 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map232 : Maps g232 (tMix true true false) :=
  certifyMap l1321 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
theorem map253 : Maps g253 (tMix true false false) :=
  certifyMap l1321 (fun i => ([0,0,1,2,0,1,0] : List ℕ).get i) (of_decide_eq_true rfl)
end Bridge
