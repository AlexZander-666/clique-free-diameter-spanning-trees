import Count25.Bounds
import Count25.Realize

/-! # All tied labelled edge patterns: feasibility, weights and witnesses -/

namespace Count25.Classify
open Count25.Local Count25.Net Count25.TreeDP

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_121_4_g004 : ∃ P : Net, Based g004 P ∧ Standard P 2 1 4 8 :=
  certify (E := g004) (k := 3) l121 (fun i ↦ ([0, 1, 2, 0] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g004_count

theorem checked_121_4 : Checked 2 1 4 8 win_121_4 :=
  ⟨cert_121_4_g004, trivial⟩

theorem std_one {P : Net} (p : one P) : Standard P 2 1 4 8 :=
  hit_standard checked_121_4 p

theorem exists_one : ∃ P : Net, one P :=
  let ⟨P,b,_⟩ := cert_121_4_g004
  ⟨P,⟨g004,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1221_4_g034 : ∃ P : Net, Based g034 P ∧ Standard P 3 2 4 60 :=
  certify (E := g034) (k := 3) l1221 (fun i ↦ ([0, 1, 2, 0, 0, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g034_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1221_4_g042 : ∃ P : Net, Based g042 P ∧ Standard P 3 2 4 60 :=
  certify (E := g042) (k := 3) l1221 (fun i ↦ ([0, 1, 1, 0, 2, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g042_count

theorem checked_1221_4 : Checked 3 2 4 60 win_1221_4 :=
  ⟨cert_1221_4_g034, cert_1221_4_g042, trivial⟩

theorem std_twoK4 {P : Net} (p : twoK4 P) : Standard P 3 2 4 60 :=
  hit_standard checked_1221_4 p

theorem exists_twoK4 : ∃ P : Net, twoK4 P :=
  let ⟨P,b,_⟩ := cert_1221_4_g034
  ⟨P,⟨g034,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1221_5_g061 : ∃ P : Net, Based g061 P ∧ Standard P 3 2 5 100 :=
  certify (E := g061) (k := 4) l1221 (fun i ↦ ([0, 1, 2, 0, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g061_count

theorem checked_1221_5 : Checked 3 2 5 100 win_1221_5 :=
  ⟨cert_1221_5_g061, trivial⟩

theorem std_twoFull {P : Net} (p : twoFull P) : Standard P 3 2 5 100 :=
  hit_standard checked_1221_5 p

theorem exists_twoFull : ∃ P : Net, twoFull P :=
  let ⟨P,b,_⟩ := cert_1221_5_g061
  ⟨P,⟨g061,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_4_g203 : ∃ P : Net, Based g203 P ∧ Standard P 3 3 4 576 :=
  certify (E := g203) (k := 3) l1231 (fun i ↦ ([0, 1, 1, 0, 2, 2, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g203_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_4_g204 : ∃ P : Net, Based g204 P ∧ Standard P 3 3 4 576 :=
  certify (E := g204) (k := 3) l1231 (fun i ↦ ([0, 1, 1, 0, 2, 0, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g204_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_4_g205 : ∃ P : Net, Based g205 P ∧ Standard P 3 3 4 576 :=
  certify (E := g205) (k := 3) l1231 (fun i ↦ ([0, 1, 1, 0, 0, 2, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g205_count

theorem checked_1231_4 : Checked 3 3 4 576 win_1231_4 :=
  ⟨cert_1231_4_g203, cert_1231_4_g204, cert_1231_4_g205, trivial⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_4_g187 : ∃ P : Net, Based g187 P ∧ Standard P 3 3 4 576 :=
  certify (E := g187) (k := 3) l1321 (fun i ↦ ([0, 1, 2, 2, 0, 0, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g187_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_4_g190 : ∃ P : Net, Based g190 P ∧ Standard P 3 3 4 576 :=
  certify (E := g190) (k := 3) l1321 (fun i ↦ ([0, 1, 2, 1, 0, 0, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g190_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_4_g193 : ∃ P : Net, Based g193 P ∧ Standard P 3 3 4 576 :=
  certify (E := g193) (k := 3) l1321 (fun i ↦ ([0, 1, 1, 2, 0, 0, 1] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g193_count

theorem checked_1321_4 : Checked 3 3 4 576 win_1321_4 :=
  ⟨cert_1321_4_g187, cert_1321_4_g190, cert_1321_4_g193, trivial⟩

theorem std_shortK4 {P : Net} (p : shortK4 P) : Standard P 3 3 4 576 :=
  p.elim (hit_standard checked_1231_4) (hit_standard checked_1321_4)

theorem exists_shortK4 : ∃ P : Net, shortK4 P :=
  let ⟨P,b,_⟩ := cert_1231_4_g203
  ⟨P,Or.inl ⟨g203,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_12221_4_g252 : ∃ P : Net, Based g252 P ∧ Standard P 4 3 4 800 :=
  certify (E := g252) (k := 3) l12221 (fun i ↦ ([0, 1, 2, 0, 0, 1, 2, 0] : List (Fin 3)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g252_count

theorem checked_12221_4 : Checked 4 3 4 800 win_12221_4 :=
  ⟨cert_12221_4_g252, trivial⟩

theorem std_longK4 {P : Net} (p : longK4 P) : Standard P 4 3 4 800 :=
  hit_standard checked_12221_4 p

theorem exists_longK4 : ∃ P : Net, longK4 P :=
  let ⟨P,b,_⟩ := cert_12221_4_g252
  ⟨P,⟨g252,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_5_g242 : ∃ P : Net, Based g242 P ∧ Standard P 3 3 5 864 :=
  certify (E := g242) (k := 4) l1231 (fun i ↦ ([0, 1, 2, 0, 3, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g242_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_5_g243 : ∃ P : Net, Based g243 P ∧ Standard P 3 3 5 864 :=
  certify (E := g243) (k := 4) l1231 (fun i ↦ ([0, 1, 2, 0, 3, 0, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g243_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_5_g244 : ∃ P : Net, Based g244 P ∧ Standard P 3 3 5 864 :=
  certify (E := g244) (k := 4) l1231 (fun i ↦ ([0, 1, 2, 0, 0, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g244_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_5_g251 : ∃ P : Net, Based g251 P ∧ Standard P 3 3 5 864 :=
  certify (E := g251) (k := 4) l1231 (fun i ↦ ([0, 1, 1, 0, 2, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g251_count

theorem checked_1231_5 : Checked 3 3 5 864 win_1231_5 :=
  ⟨cert_1231_5_g242, cert_1231_5_g243, cert_1231_5_g244, cert_1231_5_g251, trivial⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_5_g232 : ∃ P : Net, Based g232 P ∧ Standard P 3 3 5 864 :=
  certify (E := g232) (k := 4) l1321 (fun i ↦ ([0, 1, 2, 3, 0, 0, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g232_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_5_g237 : ∃ P : Net, Based g237 P ∧ Standard P 3 3 5 864 :=
  certify (E := g237) (k := 4) l1321 (fun i ↦ ([0, 1, 2, 2, 0, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g237_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_5_g240 : ∃ P : Net, Based g240 P ∧ Standard P 3 3 5 864 :=
  certify (E := g240) (k := 4) l1321 (fun i ↦ ([0, 1, 2, 1, 0, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g240_count

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_5_g241 : ∃ P : Net, Based g241 P ∧ Standard P 3 3 5 864 :=
  certify (E := g241) (k := 4) l1321 (fun i ↦ ([0, 1, 1, 2, 0, 3, 1] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g241_count

theorem checked_1321_5 : Checked 3 3 5 864 win_1321_5 :=
  ⟨cert_1321_5_g232, cert_1321_5_g237, cert_1321_5_g240, cert_1321_5_g241, trivial⟩

theorem std_shortK5 {P : Net} (p : shortK5 P) : Standard P 3 3 5 864 :=
  p.elim (hit_standard checked_1231_5) (hit_standard checked_1321_5)

theorem exists_shortK5 : ∃ P : Net, shortK5 P :=
  let ⟨P,b,_⟩ := cert_1231_5_g242
  ⟨P,Or.inl ⟨g242,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_12221_5_g255 : ∃ P : Net, Based g255 P ∧ Standard P 4 3 5 1200 :=
  certify (E := g255) (k := 4) l12221 (fun i ↦ ([0, 1, 2, 0, 3, 1, 2, 0] : List (Fin 4)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g255_count

theorem checked_12221_5 : Checked 4 3 5 1200 win_12221_5 :=
  ⟨cert_12221_5_g255, trivial⟩

theorem std_longK5 {P : Net} (p : longK5 P) : Standard P 4 3 5 1200 :=
  hit_standard checked_12221_5 p

theorem exists_longK5 : ∃ P : Net, longK5 P :=
  let ⟨P,b,_⟩ := cert_12221_5_g255
  ⟨P,⟨g255,of_decide_eq_true rfl,b⟩⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1231_6_g254 : ∃ P : Net, Based g254 P ∧ Standard P 3 3 6 1296 :=
  certify (E := g254) (k := 5) l1231 (fun i ↦ ([0, 1, 2, 0, 3, 4, 1] : List (Fin 5)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g254_count

theorem checked_1231_6 : Checked 3 3 6 1296 win_1231_6 :=
  ⟨cert_1231_6_g254, trivial⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem cert_1321_6_g253 : ∃ P : Net, Based g253 P ∧ Standard P 3 3 6 1296 :=
  certify (E := g253) (k := 5) l1321 (fun i ↦ ([0, 1, 2, 3, 0, 4, 1] : List (Fin 5)).get i)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl) g253_count

theorem checked_1321_6 : Checked 3 3 6 1296 win_1321_6 :=
  ⟨cert_1321_6_g253, trivial⟩

theorem std_threeFull {P : Net} (p : threeFull P) : Standard P 3 3 6 1296 :=
  p.elim (hit_standard checked_1231_6) (hit_standard checked_1321_6)

theorem exists_threeFull : ∃ P : Net, threeFull P :=
  let ⟨P,b,_⟩ := cert_1231_6_g254
  ⟨P,Or.inl ⟨g254,of_decide_eq_true rfl,b⟩⟩

end Count25.Classify
