/-
  lib/acc/AccLindseyM.lean — T46 shared library, P vs NP cell 5' (round 1580, route F1 step 7b). The masked
  two-player bound, over any commutative ring with a positive cone. For a mask z of length n and phi^2 <= 1, all
  sums over allV n:
    (sum_u phi u * sum_v psi v * sgn (ipM z u v))^2
      <= 2^n * sum_v sum_w psi v * psi w * (if z and (v xor w) = 0 then 2^n else 0)              (lindseyM)
  The right side counts the pairs v, w that agree on the support of z: the three-player GIP after Cauchy–Schwarz has
  removed the first player's cylinder. inner_uM evaluates the sum over u. Uses disc_step, sL_swap, len_congr,
  len_xor, cnt_sL, ipM_xor, ipM_orth.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIp3Orth
namespace LibAccLindseyM
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccGipBias (sgn sgn_xor allV tk cnt_allV)
open LibAccXorShift (xorV)
open LibAccIpOrth (allZ lenN)
open LibAccSumDelta (sL_swap)
open LibAccLindsey (len_congr len_xor cnt_sL)
open LibAccIp3Orth (ipM andV ipM_orth ipM_xor)

variable {R : Type} (K : CRing R)

/-- the masked indicator of v xor w. -/
def mI (n : Nat) (z v w : List Bool) : R := cond (allZ (andV z (xorV v w))) (tk K n) K.zero

theorem inner_uM (n : Nat) (z : List Bool) (hz : lenN z = n) (psi : List Bool → R) (v w : List Bool)
    (hv : lenN v = n) (hw : lenN w = n) :
    sL K (fun u => K.mul (K.mul (psi v) (sgn K (ipM z u v))) (K.mul (psi w) (sgn K (ipM z u w)))) (allV n)
      = K.mul (K.mul (psi v) (psi w)) (mI K n z v w) := by
  have hl : lenN v = lenN w := hv.trans hw.symm
  rw [sL_congr K _ (fun u => K.mul (K.mul (psi v) (psi w)) (sgn K (ipM z u (xorV v w)))) (fun u => by
    rw [ipM_xor z u v w hl, sgn_xor]; lib_ring) (allV n), ← mul_sL]
  have hx : lenN (xorV v w) = n := (len_xor v w hl).trans hv
  have ho := ipM_orth K z (xorV v w) (hz.trans hx.symm)
  rw [hx] at ho
  rw [ho]
  rfl

/-- **lindseyM**: the masked two-player bound. -/
theorem lindseyM (P : Pos K) (n : Nat) (z : List Bool) (hz : lenN z = n) (phi psi : List Bool → R)
    (hphi : ∀ u, P.nn (sub K K.one (K.mul (phi u) (phi u)))) :
    P.nn (sub K (K.mul (tk K n) (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n)) (allV n)))
      (K.mul (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipM z u v))) (allV n))) (allV n))
             (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipM z u v))) (allV n))) (allV n)))) := by
  have ds := disc_step K P phi hphi (fun u v => K.mul (psi v) (sgn K (ipM z u v))) (allV n) (allV n)
  have eT : sL K (fun u => sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipM z u v))) (K.mul (psi w) (sgn K (ipM z u w)))) (allV n)) (allV n)) (allV n)
      = sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n)) (allV n) := by
    rw [sL_swap K (fun u v => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipM z u v))) (K.mul (psi w) (sgn K (ipM z u w)))) (allV n)) (allV n) (allV n)]
    apply len_congr K n
    intro v hv
    show sL K (fun u => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipM z u v))) (K.mul (psi w) (sgn K (ipM z u w)))) (allV n)) (allV n) = _
    rw [sL_swap K (fun u w => K.mul (K.mul (psi v) (sgn K (ipM z u v))) (K.mul (psi w) (sgn K (ipM z u w)))) (allV n) (allV n)]
    exact len_congr K n _ _ (fun w hw => inner_uM K n z hz psi v w hv hw)
  rw [eT, cnt_sL, cnt_allV] at ds
  exact ds

end LibAccLindseyM

#print axioms LibAccLindseyM.inner_uM
#print axioms LibAccLindseyM.lindseyM
