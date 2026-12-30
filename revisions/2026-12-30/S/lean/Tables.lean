import Domain
import Lifts
import Structure
open Count25 Count25.TreeDP Count25.Local Count25.Cover SimpleGraph Trees32
namespace G32Cover
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem exact_12_4 (r : ℕ) (hr : 4 ≤ r) : ExactCell l12 r rows_12_4 3 1 1 win_12_4 :=
  certify (k := 4) check_12_4 (by unfold Root; decide) rfl (fun G h _ => lift_12_4 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_12_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l12 r rows_12_5 3 1 1 win_12_4 :=
  certify (k := 5) check_12_5 (by unfold Root; decide) rfl (fun G h _ => lift_12_4 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_131_4 : ExactCell l131 4 rows_131_4 45 3 3 win_131_4 :=
  certify (k := 4) check_131_4 (by unfold Root; decide) rfl (lift_131_4) le_rfl (Or.inl rfl)

theorem exact_131_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l131 r rows_131_5 75 1 1 win_131_5 :=
  certify (k := 5) check_131_5 (by unfold Root; decide) rfl (fun G h _ => lift_131_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_121_4 (r : ℕ) (hr : 4 ≤ r) : ExactCell l121 r rows_121_4 8 1 1 win_121_4 :=
  certify (k := 4) check_121_4 (by unfold Root; decide) rfl (fun G h _ => lift_121_4 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_121_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l121 r rows_121_5 8 1 1 win_121_4 :=
  certify (k := 5) check_121_5 (by unfold Root; decide) rfl (fun G h _ => lift_121_4 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_122_4 : ExactCell l122 4 rows_122_4 24 6 1 win_122_4 :=
  certify (k := 4) check_122_4 (by unfold Root; decide) rfl (lift_122_4) le_rfl (Or.inl rfl)

theorem exact_122_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l122 r rows_122_5 40 1 1 win_122_5 :=
  certify (k := 5) check_122_5 (by unfold Root; decide) rfl (fun G h _ => lift_122_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_13_4 : ExactCell l13 4 rows_13_4 8 3 3 win_13_4 :=
  certify (k := 4) check_13_4 (by unfold Root; decide) rfl (lift_13_4) le_rfl (Or.inl rfl)

theorem exact_13_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l13 r rows_13_5 16 1 1 win_13_5 :=
  certify (k := 5) check_13_5 (by unfold Root; decide) rfl (fun G h _ => lift_13_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_1221_4 : ExactCell l1221 4 rows_1221_4 60 6 2 win_1221_4 :=
  certify (k := 4) check_1221_4 (by unfold Root; decide) rfl (lift_1221_4) le_rfl (Or.inl rfl)

theorem exact_1221_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l1221 r rows_1221_5 100 1 1 win_1221_5 :=
  certify (k := 5) check_1221_5 (by unfold Root; decide) rfl (fun G h _ => lift_1221_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_14_4 : ExactCell l14 4 rows_14_4 45 7 3 win_14_4 :=
  certify (k := 4) check_14_4 (by unfold Root; decide) rfl (lift_14_4) le_rfl (Or.inl rfl)

theorem exact_14_5 : ExactCell l14 5 rows_14_5 75 6 6 win_14_5 :=
  certify (k := 5) check_14_5 (by unfold Root; decide) rfl (lift_14_5) le_rfl (Or.inl rfl)

theorem exact_14_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l14 r rows_14_6 125 1 1 win_14_6 :=
  certify (k := 6) check_14_6 (by unfold Root; decide) rfl (fun G h _ => lift_14_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_141_4 : ExactCell l141 4 rows_141_4 384 7 3 win_141_4 :=
  certify (k := 4) check_141_4 (by unfold Root; decide) rfl (lift_141_4) le_rfl (Or.inl rfl)

theorem exact_141_5 : ExactCell l141 5 rows_141_5 576 6 6 win_141_5 :=
  certify (k := 5) check_141_5 (by unfold Root; decide) rfl (lift_141_5) le_rfl (Or.inl rfl)

theorem exact_141_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l141 r rows_141_6 864 1 1 win_141_6 :=
  certify (k := 6) check_141_6 (by unfold Root; decide) rfl (fun G h _ => lift_141_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_123_4 : ExactCell l123 4 rows_123_4 120 22 3 win_123_4 :=
  certify (k := 4) check_123_4 (by unfold Root; decide) rfl (lift_123_4) le_rfl (Or.inl rfl)

theorem exact_123_5 : ExactCell l123 5 rows_123_5 200 10 1 win_123_5 :=
  certify (k := 5) check_123_5 (by unfold Root; decide) rfl (lift_123_5) le_rfl (Or.inl rfl)

theorem exact_123_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l123 r rows_123_6 300 1 1 win_123_6 :=
  certify (k := 6) check_123_6 (by unfold Root; decide) rfl (fun G h _ => lift_123_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_132_4 : ExactCell l132 4 rows_132_4 224 22 6 win_132_4 :=
  certify (k := 4) check_132_4 (by unfold Root; decide) rfl (lift_132_4) le_rfl (Or.inl rfl)

theorem exact_132_5 : ExactCell l132 5 rows_132_5 360 10 3 win_132_5 :=
  certify (k := 5) check_132_5 (by unfold Root; decide) rfl (lift_132_5) le_rfl (Or.inl rfl)

theorem exact_132_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l132 r rows_132_6 540 1 1 win_132_6 :=
  certify (k := 6) check_132_6 (by unfold Root; decide) rfl (fun G h _ => lift_132_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_1231_4 : ExactCell l1231 4 rows_1231_4 576 40 3 win_1231_4 :=
  certify (k := 4) check_1231_4 (by unfold Root; decide) rfl (lift_1231_4) le_rfl (Or.inl rfl)

theorem exact_1231_5 : ExactCell l1231 5 rows_1231_5 864 10 4 win_1231_5 :=
  certify (k := 5) check_1231_5 (by unfold Root; decide) rfl (lift_1231_5) le_rfl (Or.inl rfl)

theorem exact_1231_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l1231 r rows_1231_6 1296 1 1 win_1231_6 :=
  certify (k := 6) check_1231_6 (by unfold Root; decide) rfl (fun G h _ => lift_1231_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_1321_4 : ExactCell l1321 4 rows_1321_4 576 22 3 win_1321_4 :=
  certify (k := 4) check_1321_4 (by unfold Root; decide) rfl (lift_1321_4) le_rfl (Or.inl rfl)

theorem exact_1321_5 : ExactCell l1321 5 rows_1321_5 864 10 4 win_1321_5 :=
  certify (k := 5) check_1321_5 (by unfold Root; decide) rfl (lift_1321_5) le_rfl (Or.inl rfl)

theorem exact_1321_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l1321 r rows_1321_6 1296 1 1 win_1321_6 :=
  certify (k := 6) check_1321_6 (by unfold Root; decide) rfl (fun G h _ => lift_1321_6 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_1222_4 : ExactCell l1222 4 rows_1222_4 320 26 1 win_1222_4 :=
  certify (k := 4) check_1222_4 (by unfold Root; decide) rfl (lift_1222_4) le_rfl (Or.inl rfl)

theorem exact_1222_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l1222 r rows_1222_5 480 1 1 win_1222_5 :=
  certify (k := 5) check_1222_5 (by unfold Root; decide) rfl (fun G h _ => lift_1222_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_1222_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l1222 r rows_1222_6 480 1 1 win_1222_5 :=
  certify (k := 6) check_1222_6 (by unfold Root; decide) rfl (fun G h _ => lift_1222_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_12221_4 : ExactCell l12221 4 rows_12221_4 800 26 1 win_12221_4 :=
  certify (k := 4) check_12221_4 (by unfold Root; decide) rfl (lift_12221_4) le_rfl (Or.inl rfl)

theorem exact_12221_5 (r : ℕ) (hr : 5 ≤ r) : ExactCell l12221 r rows_12221_5 1200 1 1 win_12221_5 :=
  certify (k := 5) check_12221_5 (by unfold Root; decide) rfl (fun G h _ => lift_12221_5 G h) hr (Or.inr (of_decide_eq_true rfl))

theorem exact_12221_6 (r : ℕ) (hr : 6 ≤ r) : ExactCell l12221 r rows_12221_6 1200 1 1 win_12221_5 :=
  certify (k := 6) check_12221_6 (by unfold Root; decide) rfl (fun G h _ => lift_12221_5 G h) hr (Or.inr (of_decide_eq_true rfl))

end G32Cover
