/-
  lang/StickRed — T53, cycle 828 (step 3): **exponents of the 𝔽_p-valued characters reduce mod p − 1** (ZMod.fermat, x^p = x,
  for every x including 0), so the Jacobi sum of ψ^A, ψ^B (ψ(x) = x^m) is the Stick1/StickConv sum with reduced exponents:
    red1     x^(A+1 + (p−1)) = x^(A+1)
    redq     x^(A+1 + (p−1)q) = x^(A+1)
    jac_red  Σ_x x^(A+1 + (p−1)q) (1 − x)^(B+1 + (p−1)r) = Σ_x x^(A+1) (1 − x)^(B+1)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.StickConv
import lib.RingTac
import lib.Semi

namespace StickRed

open FTAChain ZMod YMChain Frobenius

variable (J : Nat)

theorem red1 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (A : Nat) (x : Zp (J + 1)) :
    pw (ring (J + 1)) x (A + 1 + (J + 1)) = pw (ring (J + 1)) x (A + 1) := by
  rw [show A + 1 + (J + 1) = A + (J + 1 + 1) by lib_nat, HasseCM.pw_add' (ring (J + 1)) x A (J + 1 + 1), ZMod.fermat J hpr x]
  rfl

theorem redq (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (A : Nat) (x : Zp (J + 1)) :
    ∀ q : Nat, pw (ring (J + 1)) x (A + 1 + (J + 1) * q) = pw (ring (J + 1)) x (A + 1)
  | 0 => by rw [show A + 1 + (J + 1) * 0 = A + 1 by lib_nat]
  | q + 1 => by
    rw [show A + 1 + (J + 1) * (q + 1) = (A + (J + 1) * q) + 1 + (J + 1) by lib_nat, red1 J hpr (A + (J + 1) * q) x,
      show A + (J + 1) * q + 1 = A + 1 + (J + 1) * q by lib_nat]
    exact redq hpr A x q

theorem jac_red (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (A B q r : Nat) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x (A + 1 + (J + 1) * q))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (B + 1 + (J + 1) * r)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) =
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x (A + 1))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (B + 1)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) :=
  sumK_ext (ring (J + 1)) _ _ (fun x => by rw [redq J hpr A x q, redq J hpr B _ r]) _

end StickRed

#print axioms StickRed.red1
#print axioms StickRed.redq
#print axioms StickRed.jac_red
