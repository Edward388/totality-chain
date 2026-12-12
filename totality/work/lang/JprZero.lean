/-
  lang/JprZero — T49 (general): **a Jacobi product with a vanishing factor vanishes**:
    jpr_zero    J(ψ^(i+1), ψ) = 0 and i + 1 ≤ k ⇒ ∏_(i' ≤ k) J(ψ^(i'), ψ) = 0
  (applied after a ring map, e.g. to show that the primary element A lies in a prime P_t).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GaussPowN
import lib.RingTac

namespace JprZero

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CharSumGen

variable {S : Type} (E : CRing S) (j : Nat) (ψ : Zp (j + 1 + 1) → S)

theorem jpr_zero (i : Nat) (hz : J2 E j (psp E j ψ (i + 1)) ψ = E.zero) : ∀ k, i + 1 ≤ k → jpr E j ψ k = E.zero
  | 0, h => absurd h (fun h' => nomatch h')
  | k + 1, h => by
    show E.mul (jpr E j ψ k) (J2 E j (psp E j ψ (k + 1)) ψ) = E.zero
    by_cases e : i = k
    · rw [← e, hz]; lib_ring
    · rw [jpr_zero i hz k (Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ h) e)]; lib_ring

end JprZero

#print axioms JprZero.jpr_zero
