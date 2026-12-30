import Count25.Runs

/-! # Complete solutions at excess zero to three, with all parameter boundaries -/

open SimpleGraph
namespace Count25
namespace Classify

open Net Layout
variable {d r : ℕ}

theorem zero (hd : 3 ≤ d) (hr : 4 ≤ r) : Solution 0 d r 0 1 Empty :=
  finish hd hr (Nat.zero_le _) (zero_upper d r) ⟨[],rfl⟩
    (fun _ e ↦ (congrArg (fun L ↦ Available L 0 0 r 1) e).mpr (no_run r))

theorem first (hd : 3 ≤ d) (hr : 4 ≤ r) : Solution 1 d r 2 8 (Solo one) :=
  finish_solo hd hr ((Nat.le_succ 2).trans hd) (one_upper d r) exists_one
    (fun h ↦ (std_one h).relax hr)

theorem second_4_3 : Solution 2 3 4 3 60 (Solo twoK4) :=
  finish_solo le_rfl le_rfl le_rfl two_short exists_twoK4 std_twoK4

theorem second_4_long (hd : 4 ≤ d) : Solution 2 d 4 4 64 Double :=
  let ⟨P,p⟩ := exists_one
  finish ((Nat.le_succ 3).trans hd) le_rfl hd (two_long d) ⟨[P,P],P,P,rfl,p,p⟩
    (fun _ ⟨_,_,e,a,b⟩ ↦ (congrArg (fun L ↦ Available L 4 2 4 64) e).mpr
      (add_run (std_one a) (solo_ready (std_one b))))

theorem second_free (hd : 3 ≤ d) (hr : 5 ≤ r) : Solution 2 d r 3 100 (Solo twoFull) :=
  finish_solo hd ((Nat.le_succ 4).trans hr) hd (two_full d r) exists_twoFull
    (fun h ↦ (std_twoFull h).relax hr)

theorem third_4_3 : Solution 3 3 4 3 576 (Solo shortK4) :=
  finish_solo le_rfl le_rfl le_rfl three_short4 exists_shortK4 std_shortK4

theorem third_4_long (hd : 4 ≤ d) : Solution 3 d 4 4 800 (Solo longK4) :=
  finish_solo ((Nat.le_succ 3).trans hd) le_rfl hd (three_long4 d) exists_longK4 std_longK4

theorem third_5_3 : Solution 3 3 5 3 864 (Solo shortK5) :=
  finish_solo le_rfl (Nat.le_succ 4) le_rfl three_short5 exists_shortK5 std_shortK5

theorem third_5_long (hd : 4 ≤ d) : Solution 3 d 5 4 1200 (Solo longK5) :=
  finish_solo ((Nat.le_succ 3).trans hd) (Nat.le_succ 4) hd (three_long5 d) exists_longK5
    std_longK5

theorem third_free (hd : 3 ≤ d) (hr : 6 ≤ r) : Solution 3 d r 3 1296 (Solo threeFull) :=
  finish_solo hd ((Nat.le_succ 4).trans ((Nat.le_succ 5).trans hr)) hd
    (three_full d r) exists_threeFull (fun h ↦ (std_threeFull h).relax hr)

end Classify
end Count25
