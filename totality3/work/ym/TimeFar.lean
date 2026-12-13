/-
  ym/TimeFar — T45C-g5 step 6d(ii): two sites whose time coordinates are far apart on the periodic box are far in
  the torus distance dT of ym/TorusFar, as required by the hypothesis `hfar` of the clustering bound
  GapWilsonLim.gap_wilson_lim.  For time indices a and a + D with k < D and D + k < 2H (far in both directions
  around the time circle of length 2H):
    time_far_dc    ¬ dc H k (a − H) (a + D − H)
    time_far_site  ¬ dT H k (site H a c) (site H (a + D) d)       for all spatial indices c, d
  Proof by the three cases of the winding number m: m = 0 gives D + k = j ≤ 2k, m ≥ 1 gives 2H ≤ D + k, m < 0 gives
  D + k + 2H|m| = j ≤ 2k.  Lean 4 core only, no axioms.
-/
import ym.TorusFar
import ym.SiteSum

namespace TimeFar

open Open.YangMills Open.YangMillsC TorusFar SiteSum

/-- **far time coordinates are far in the periodic distance** -/
theorem time_far_dc (H k a D : Nat) (h1 : k < D) (h2 : D + k < 2 * H) :
    ¬ dc H k (Int.ofNat a - Int.ofNat H) (Int.ofNat (a + D) - Int.ofNat H) := by
  intro hd
  obtain ⟨j, m, hj, he⟩ := hd
  have ea : Int.ofNat (a + D) = Int.ofNat a + Int.ofNat D := rfl
  have ek : Int.ofNat (D + k) = Int.ofNat D + Int.ofNat k := rfl
  rw [ea] at he
  have e1 : Int.ofNat (D + k) = Int.ofNat j + Int.ofNat (2 * H) * m := by
    rw [ek]
    calc Int.ofNat D + Int.ofNat k
        = (Int.ofNat a + Int.ofNat D - Int.ofNat H + Int.ofNat k) - (Int.ofNat a - Int.ofNat H) := by lib_int
      _ = (Int.ofNat a - Int.ofNat H + Int.ofNat j + Int.ofNat (2 * H) * m) - (Int.ofNat a - Int.ofNat H) := by
          rw [he]
      _ = Int.ofNat j + Int.ofNat (2 * H) * m := by lib_int
  have s1 : Nat.succ (k + k) ≤ k + 1 + k := Nat.le_of_eq (by lib_nat)
  have hjk : j < D + k :=
    Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_trans s1 (Nat.add_le_add_right h1 k))
  cases m with
  | ofNat n =>
    have e2 : D + k = j + 2 * H * n := Int.ofNat.inj e1
    cases n with
    | zero =>
      have c : j < j + 2 * H * 0 := by rw [← e2]; exact hjk
      exact Nat.lt_irrefl j c
    | succ n =>
      have c : 2 * H ≤ D + k := by
        rw [e2]; exact Nat.le.intro (show 2 * H + (j + 2 * H * n) = j + 2 * H * (n + 1) by lib_nat)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 c)
  | negSucc n =>
    have em : Int.ofNat (2 * H) * Int.negSucc n = - Int.ofNat (2 * H * (n + 1)) := rfl
    have ex : Int.ofNat (D + k + 2 * H * (n + 1)) = Int.ofNat (D + k) + Int.ofNat (2 * H * (n + 1)) := rfl
    have e3 : Int.ofNat (D + k + 2 * H * (n + 1)) = Int.ofNat j := by
      rw [ex, e1, em]
      lib_int
    have c : D + k ≤ j := Nat.le.intro (Int.ofNat.inj e3)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjk c)

/-- **sites with far time indices are far on the torus** -/
theorem time_far_site (H k a D c1 c2 c3 d1 d2 d3 : Nat) (h1 : k < D) (h2 : D + k < 2 * H) :
    ¬ dT H k (site H a c1 c2 c3) (site H (a + D) d1 d2 d3) :=
  fun hd => time_far_dc H k a D h1 h2 hd.1

end TimeFar

#print axioms TimeFar.time_far_dc
#print axioms TimeFar.time_far_site
