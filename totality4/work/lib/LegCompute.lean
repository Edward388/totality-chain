/-
  lib/LegCompute.lean — T46 shared library, cycle 122: deciding the Legendre symbol by computation (Euler's criterion + fast exponentiation).

  For p = 2m + 3 prime (Prime1 (k m)):
    pw_val          (aⁿ in ℤ/p).val = md p (aⁿ)
    qr_of_pm        p ∤ a, pm a (m+1) p = 1 ⇒ ∃ b, b² = a (mod p)
    nqr_of_pm       pm a (m+1) p ≠ 1 ⇒ a is not a square mod p (a ≠ 0)
  (Turns agent2 MonskyCheck's Legendre computations into theorems: computed value + primality alone give squareness without axioms.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FastPowMod
import lib.EulerCrit

namespace LibLegC
open LibMod LibEulerCrit LibZp LibFPM

theorem pw_val (K' : Nat) (a : Nat) : ∀ n, (LibRing.pw (znR K') (mk K' a) n).val = md (K' + 1) (a ^ n)
  | 0 => rfl
  | n + 1 => by
    show md (K' + 1) ((LibRing.pw (znR K') (mk K' a) n).val * (mk K' a).val) = md (K' + 1) (a ^ n * a)
    rw [pw_val K' a n]
    show md (K' + 1) (md (K' + 1) (a ^ n) * md (K' + 1) a) = _
    rw [← md_mul (pos K')]

variable (m : Nat) (hp : Prime1 (k m))

include hp in
/-- **Computed 1 ⇒ quadratic residue.** -/
theorem qr_of_pm (a : Nat) (ha : mk (k m) a ≠ (znR (k m)).zero) (h : pm a (m + 1) (k m + 1) = 1) :
    ∃ b, (znR (k m)).mul b b = mk (k m) a := by
  apply (euler_criterion m hp (mk (k m) a) ha).1
  apply LibMod.ext
  rw [pw_val, ← pm_spec (pos (k m)), h]
  exact (md_of_lt (pos (k m)) (one_lt m)).symm

include hp in
/-- **If the computed value is not 1, nonresidue.** -/
theorem nqr_of_pm (a : Nat) (ha : mk (k m) a ≠ (znR (k m)).zero) (h : pm a (m + 1) (k m + 1) ≠ 1) :
    ¬ ∃ b, (znR (k m)).mul b b = mk (k m) a := by
  intro hb
  have e := (euler_criterion m hp (mk (k m) a) ha).2 hb
  apply h
  have := congrArg Subtype.val e
  rw [pw_val] at this
  rw [pm_spec (pos (k m)), this]
  exact md_of_lt (pos (k m)) (one_lt m)

end LibLegC

#print axioms LibLegC.pw_val
#print axioms LibLegC.qr_of_pm
#print axioms LibLegC.nqr_of_pm
