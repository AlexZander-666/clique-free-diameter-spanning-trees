import Count25.Profile
import Count25.Local.B122
import Count25.Local.B1221
import Count25.Local.B13
import Count25.Local.B131

/-! # Complete ordered run profiles of excess 2 -/

namespace Count25.Classify
open Count25.Local Count25.Net

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem shapes2 (A : Net) (a : A.Atom) (k : A.cost = 2) :
    Profile A l122 2 ∨
    Profile A l1221 3 ∨
    Profile A l13 1 ∨
    Profile A l131 2 :=
  letI := Fintype.ofFinite A.V
  have t0 := finite_profiles a k (of_decide_eq_true rfl)
    (fun h x1 x2 x3 x4 ↦
      (h = 2 ∧ x1 = 2 ∧ x2 = 2 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 3 ∧ x1 = 2 ∧ x2 = 2 ∧ x3 = 1 ∧ x4 = 0) ∨
      (h = 1 ∧ x1 = 3 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 2 ∧ x1 = 3 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0)) (of_decide_eq_true rfl)
  (t0.imp (fun t0 ↦ (identify (l := l122) a.1 (show Size A 2 2 2 0 0 from t0) (of_decide_eq_true rfl)))
     (fun t1 ↦ (t1.imp (fun t1 ↦ (identify (l := l1221) a.1 (show Size A 3 2 2 1 0 from t1) (of_decide_eq_true rfl)))
      (fun t2 ↦ (t2.imp (fun t2 ↦ (identify (l := l13) a.1 (show Size A 1 3 0 0 0 from t2) (of_decide_eq_true rfl)))
       (fun t3 ↦ (identify (l := l131) a.1 (show Size A 2 3 1 0 0 from t3) (of_decide_eq_true rfl))))))))

end Count25.Classify
