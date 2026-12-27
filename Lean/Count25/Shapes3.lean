import Count25.Profile
import Count25.Local.B1222
import Count25.Local.B12221
import Count25.Local.B123
import Count25.Local.B1231
import Count25.Local.B132
import Count25.Local.B1321
import Count25.Local.B14
import Count25.Local.B141

/-! # Complete ordered run profiles of excess 3 -/

namespace Count25.Classify
open Count25.Local Count25.Net

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem shapes3 (A : Net) (a : A.Atom) (k : A.cost = 3) :
    Profile A l1222 3 ∨
    Profile A l12221 4 ∨
    Profile A l123 2 ∨
    Profile A l1231 3 ∨
    Profile A l132 2 ∨
    Profile A l1321 3 ∨
    Profile A l14 1 ∨
    Profile A l141 2 :=
  letI := Fintype.ofFinite A.V
  have t0 := finite_profiles a k (of_decide_eq_true rfl)
    (fun h x1 x2 x3 x4 ↦
      (h = 3 ∧ x1 = 2 ∧ x2 = 2 ∧ x3 = 2 ∧ x4 = 0) ∨
      (h = 4 ∧ x1 = 2 ∧ x2 = 2 ∧ x3 = 2 ∧ x4 = 1) ∨
      (h = 2 ∧ x1 = 2 ∧ x2 = 3 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 3 ∧ x1 = 2 ∧ x2 = 3 ∧ x3 = 1 ∧ x4 = 0) ∨
      (h = 2 ∧ x1 = 3 ∧ x2 = 2 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 3 ∧ x1 = 3 ∧ x2 = 2 ∧ x3 = 1 ∧ x4 = 0) ∨
      (h = 1 ∧ x1 = 4 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
      (h = 2 ∧ x1 = 4 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0)) (of_decide_eq_true rfl)
  (t0.imp (fun t0 ↦ (identify (l := l1222) a.1 (show Size A 3 2 2 2 0 from t0) (of_decide_eq_true rfl)))
     (fun t1 ↦ (t1.imp (fun t1 ↦ (identify (l := l12221) a.1 (show Size A 4 2 2 2 1 from t1) (of_decide_eq_true rfl)))
      (fun t2 ↦ (t2.imp (fun t2 ↦ (identify (l := l123) a.1 (show Size A 2 2 3 0 0 from t2) (of_decide_eq_true rfl)))
       (fun t3 ↦ (t3.imp (fun t3 ↦ (identify (l := l1231) a.1 (show Size A 3 2 3 1 0 from t3) (of_decide_eq_true rfl)))
        (fun t4 ↦ (t4.imp (fun t4 ↦ (identify (l := l132) a.1 (show Size A 2 3 2 0 0 from t4) (of_decide_eq_true rfl)))
         (fun t5 ↦ (t5.imp (fun t5 ↦ (identify (l := l1321) a.1 (show Size A 3 3 2 1 0 from t5) (of_decide_eq_true rfl)))
          (fun t6 ↦ (t6.imp (fun t6 ↦ (identify (l := l14) a.1 (show Size A 1 4 0 0 0 from t6) (of_decide_eq_true rfl)))
           (fun t7 ↦ (identify (l := l141) a.1 (show Size A 2 4 1 0 0 from t7) (of_decide_eq_true rfl))))))))))))))))

end Count25.Classify
