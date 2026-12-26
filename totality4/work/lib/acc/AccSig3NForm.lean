/-
  lib/acc/AccSig3NForm.lean — T46 shared library, P vs NP cell 5' (round 710). **sig3_nlogn in terms of the input
  length.** With N = |tB W n| (n = m + 1 >= 1): N <= n (137 W + 178) (len_le), so a depth-2 MOD_6 circuit deciding
  Sig3Lang at length N with Wc wires has 2 J N <= (137 W + 178) (224 Wc + n) whenever 224 * 2^J <= n (sig3_nform).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBLen
import lib.acc.AccSig3NLogN
namespace LibAccSig3NForm
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gval)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6G (getB)
open LibAccSig3Mod3 (tB)

theorem len_le (W m : Nat) : (tB W (m + 1)).length ≤ (m + 1) * (137 * W + 178) := by
  rw [LibAccTBLen.len_tB]
  have e : (m + 1) * (137 * W + 178) = (m + 1) * (130 * W + 164) + (m * (7 * W + 14) + (7 * W + 14)) := by
    rw [show (137 * W + 178) = (130 * W + 164) + (7 * W + 14) by generalize W = b; lib_nat, Nat.left_distrib,
      show (m + 1) * (7 * W + 14) = m * (7 * W + 14) + (7 * W + 14) from Nat.succ_mul m _]
  rw [e, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- **n log n wires for Sigma_3-SAT, in the input length N.** -/
theorem sig3_nform (m W J : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (T (md 6 (gsum (gval (tB W (m + 1)).length a h (getB y)) r)) = true ↔ Sig3Lang y))
    (hJ : 8 * 28 * 2 ^ J ≤ m + 1) :
    2 * J * (tB W (m + 1)).length
      ≤ (137 * W + 178) * (8 * 28 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r + (m + 1)) := by
  have h1 := LibAccSig3NLogN.sig3_nlogn m W J hW a h r T hD hJ
  have h2 := Nat.mul_le_mul_left (2 * J) (len_le W m)
  refine Nat.le_trans h2 ?_
  have e : 2 * J * ((m + 1) * (137 * W + 178)) = (137 * W + 178) * (2 * (m + 1) * J) := by
    generalize m + 1 = v; generalize 137 * W + 178 = w; generalize J = j; lib_nat
  rw [e]
  exact Nat.mul_le_mul_left _ h1

end LibAccSig3NForm

#print axioms LibAccSig3NForm.len_le
#print axioms LibAccSig3NForm.sig3_nform
