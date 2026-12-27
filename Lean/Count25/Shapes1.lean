import Count25.Profile
import Count25.Local.B12
import Count25.Local.B121

/-! # Complete ordered run profiles of excess 1 -/

namespace Count25.Classify
open Count25.Local Count25.Net

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem shapes1 (A : Net) (a : A.Atom) (k : A.cost = 1) :
    Profile A l12 1 ∨
    Profile A l121 2 :=
  letI := Fintype.ofFinite A.V
  have t0 := finite_profiles a k (of_decide_eq_true rfl)
    (fun h x1 x2 x3 x4 ↦
      (h = 1 ∧ x1 = 2 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 2 ∧ x1 = 2 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0)) (of_decide_eq_true rfl)
  (t0.imp (fun t0 ↦ (identify (l := l12) a.1 (show Size A 1 2 0 0 0 from t0) (of_decide_eq_true rfl)))
     (fun t1 ↦ (identify (l := l121) a.1 (show Size A 2 2 1 0 0 from t1) (of_decide_eq_true rfl))))

end Count25.Classify
