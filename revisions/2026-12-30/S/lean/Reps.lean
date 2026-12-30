import Charts
open Count25 Count25.Local Orb
namespace Trees32
set_option maxHeartbeats 1600000
def place_g004 : V 3 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0)] : List (ℕ × ℕ)).get i
theorem chart_g004 : linked (singleEnd.pairs true false) g004 8 :=
  linkChart _ place_g004 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g004_count
def place_g042 : V 5 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g042 : linked (shortPair true) g042 60 :=
  linkChart _ place_g042 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g042_count
def place_g034 : V 5 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g034 : linked (shortPair false) g034 60 :=
  linkChart _ place_g034 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g034_count
def place_g061 : V 5 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g061 : linked (short.pairs true false) g061 100 :=
  linkChart _ place_g061 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g061_count
def place_g205 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g205 : linked (short.mixed true true) g205 576 :=
  linkChart _ place_g205 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g205_count
def place_g204 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g204 : linked (short.mixed true true) g204 576 :=
  linkChart _ place_g204 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g204_count
def place_g203 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 2), (2, 0), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g203 : linked (short.mixed true true) g203 576 :=
  linkChart _ place_g203 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g203_count
def place_g251 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g251 : linked (short.mixed true false) g251 864 :=
  linkChart _ place_g251 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g251_count
def place_g244 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g244 : linked (short.mixed false true) g244 864 :=
  linkChart _ place_g244 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g244_count
def place_g243 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g243 : linked (short.mixed false true) g243 864 :=
  linkChart _ place_g243 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g243_count
def place_g242 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 2), (2, 0), (2, 1), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g242 : linked (short.mixed false true) g242 864 :=
  linkChart _ place_g242 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g242_count
def place_g254 : V 6 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0)] : List (ℕ × ℕ)).get i
theorem chart_g254 : linked (short.mixed false false) g254 1296 :=
  linkChart _ place_g254 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g254_count
def place_g193 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 1), (2, 2), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g193 : linked (short.mixed true true) g193 576 :=
  linkChart _ place_g193 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g193_count
def place_g190 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 2), (2, 1), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g190 : linked (short.mixed true true) g190 576 :=
  linkChart _ place_g190 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g190_count
def place_g187 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 2), (2, 0), (2, 1), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g187 : linked (short.mixed true true) g187 576 :=
  linkChart _ place_g187 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g187_count
def place_g241 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 1), (2, 2), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g241 : linked (short.mixed false true) g241 864 :=
  linkChart _ place_g241 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g241_count
def place_g240 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 2), (2, 1), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g240 : linked (short.mixed false true) g240 864 :=
  linkChart _ place_g240 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g240_count
def place_g237 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 2), (2, 0), (2, 1), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g237 : linked (short.mixed false true) g237 864 :=
  linkChart _ place_g237 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g237_count
def place_g232 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 1), (2, 2), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g232 : linked (short.mixed true false) g232 864 :=
  linkChart _ place_g232 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g232_count
def place_g253 : V 6 → ℕ × ℕ := fun i => ([(3, 0), (2, 0), (2, 1), (2, 2), (1, 0), (1, 1), (0, 0)] : List (ℕ × ℕ)).get i
theorem chart_g253 : linked (short.mixed false false) g253 1296 :=
  linkChart _ place_g253 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g253_count
def place_g252 : V 7 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)] : List (ℕ × ℕ)).get i
theorem chart_g252 : linked (threeEnd.pairs true true) g252 800 :=
  linkChart _ place_g252 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g252_count
def place_g255 : V 7 → ℕ × ℕ := fun i => ([(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)] : List (ℕ × ℕ)).get i
theorem chart_g255 : linked (threeEnd.pairs true false) g255 1200 :=
  linkChart _ place_g255 _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl g255_count
end Trees32
