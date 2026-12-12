/-
  lib/ASU2Dim.lean — T46 shared library (G2536–G2537, for agent3 (SU(2) dimensions and the centre)):
    chi_two_dim       χ_m(2) = m + 1                      (dimension of the spin m/2 representation)
    chi_negtwo_dim    χ_m(−2) = (−1)^m (m + 1)             (the central element −1)
    dim_sum           2ⁿ = Σ_{m ≤ n} ballot(n, m) (m + 1)
    center_sum        (−2)ⁿ = Σ_{m ≤ n} ballot(n, m) (−1)^m (m + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASU2Exp

namespace LibASU2Dim
open LibInt LibAVPoly LibAWeil LibASU2 LibASU2Mom LibASU2Exp

theorem chi_two_dim : ∀ m, chi 2 m = ((m : Nat) : Int) + 1
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show 2 * chi 2 (m + 1) - 1 * chi 2 m = ((m + 2 : Nat) : Int) + 1
    rw [chi_two_dim (m + 1), chi_two_dim m]
    show 2 * ((m : Int) + 1 + 1) - 1 * ((m : Int) + 1) = (m : Int) + 1 + 1 + 1
    lib_int

theorem chi_negtwo_dim : ∀ m, chi (-2) m = powZ (-1) m * (((m : Nat) : Int) + 1)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show -2 * chi (-2) (m + 1) - 1 * chi (-2) m = -1 * (-1 * powZ (-1) m) * (((m + 2 : Nat) : Int) + 1)
    rw [chi_negtwo_dim (m + 1), chi_negtwo_dim m]
    show -2 * (-1 * powZ (-1) m * ((m : Int) + 1 + 1)) - 1 * (powZ (-1) m * ((m : Int) + 1))
      = -1 * (-1 * powZ (-1) m) * ((m : Int) + 1 + 1 + 1)
    generalize powZ (-1) m = P
    lib_int

/-- **Dimension count.** -/
theorem dim_sum (n : Nat) : powZ 2 n = sr (fun m => (ballot n m : Int) * (((m : Nat) : Int) + 1)) (n + 1) := by
  rw [expand]
  exact sr_congr _ _ (fun m => by show (ballot n m : Int) * chi 2 m = _; rw [chi_two_dim]) (n + 1)

/-- **Value at the central element.** -/
theorem center_sum (n : Nat) :
    powZ (-2) n = sr (fun m => (ballot n m : Int) * (powZ (-1) m * (((m : Nat) : Int) + 1))) (n + 1) := by
  rw [expand]
  exact sr_congr _ _ (fun m => by show (ballot n m : Int) * chi (-2) m = _; rw [chi_negtwo_dim]) (n + 1)

end LibASU2Dim

#print axioms LibASU2Dim.chi_two_dim
#print axioms LibASU2Dim.chi_negtwo_dim
#print axioms LibASU2Dim.dim_sum
#print axioms LibASU2Dim.center_sum
