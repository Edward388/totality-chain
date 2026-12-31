/-
  lib/acc/AccCylRegroup.lean — T46 shared library, P vs NP cell 5' (round 1584, route F1 step 8b). After cyl_step
  removes the cylinder C(u, z) from a three-player sum with H(z,u,v) = A(u,v) * (B(v,z) * (-1)^GIP(z,u,v)), the
  remaining sum regroups, for each pair (v, w), into a two-player sum over (z, u) masked by d = v xor w:
    sum_z sum_u sum_v sum_w H(z,u,v) H(z,u,w)
      = sum_v sum_w sum_z (B(v,z) B(w,z)) * sum_u (A(u,v) A(u,w)) * (-1)^GIP(v xor w, u, z)              (regroup)
  which is the form of lindseyM with the mask v xor w. ipM_swap13: GIP(z,u,v) = GIP(v,u,z).
  Uses ipM_xor, sgn_xor, sL_swap, len_congr, len_xor.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCylStep
namespace LibAccCylRegroup
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep
open LibAccGipBias (sgn sgn_xor allV)
open LibAccXorShift (xorV)
open LibAccIpOrth (lenN)
open LibAccSumDelta (sL_swap)
open LibAccLindsey (len_congr len_xor)
open LibAccIp3Orth (ipM ipM_xor)

variable {R : Type} (K : CRing R)

theorem and3_swap (a b c : Bool) : (a && b && c) = (c && b && a) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **ipM_swap13**: the masked inner product is symmetric in its first and third lists. -/
theorem ipM_swap13 : ∀ z u v : List Bool, ipM z u v = ipM v u z
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, [] => rfl
  | [], _ :: _, _ :: _ => rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: z, b :: u, c :: v => by
    show xor (a && b && c) (ipM z u v) = xor (c && b && a) (ipM v u z)
    rw [and3_swap a b c, ipM_swap13 z u v]

/-- the summand H(z,u,v) = A(u,v) * (B(v,z) * sgn GIP(z,u,v)). -/
def Hc (A : List Bool → List Bool → R) (B : List Bool → List Bool → R) (z u v : List Bool) : R :=
  K.mul (A u v) (K.mul (B v z) (sgn K (ipM z u v)))

theorem pair_sign (A B : List Bool → List Bool → R) (z u v w : List Bool) (h : lenN v = lenN w) :
    K.mul (Hc K A B z u v) (Hc K A B z u w)
      = K.mul (K.mul (B v z) (B w z)) (K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) u z))) := by
  unfold Hc
  rw [← ipM_swap13 z u (xorV v w), ipM_xor z u v w h, sgn_xor]
  lib_ring

/-- **regroup**: the sum left by cyl_step, as two-player sums masked by v xor w. -/
theorem regroup (n : Nat) (A B : List Bool → List Bool → R) :
    sL K (fun z => sL K (fun u => sL K (fun v => sL K (fun w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n)) (allV n)) (allV n)
      = sL K (fun v => sL K (fun w => sL K (fun z => K.mul (K.mul (B v z) (B w z))
          (sL K (fun u => K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) u z))) (allV n))) (allV n)) (allV n)) (allV n) := by
  -- move v, w to the outside: z u v w -> v w z u
  rw [sL_congr K _ (fun z => sL K (fun v => sL K (fun u => sL K (fun w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n)) (allV n))
      (fun z => sL_swap K (fun u v => sL K (fun w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n) (allV n)) (allV n)]
  rw [sL_swap K (fun z v => sL K (fun u => sL K (fun w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n)) (allV n) (allV n)]
  apply len_congr K n
  intro v hv
  show sL K (fun z => sL K (fun u => sL K (fun w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n)) (allV n) = _
  rw [sL_congr K _ (fun z => sL K (fun w => sL K (fun u => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n))
      (fun z => sL_swap K (fun u w => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n) (allV n)) (allV n)]
  rw [sL_swap K (fun z w => sL K (fun u => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n) (allV n)]
  apply len_congr K n
  intro w hw
  show sL K (fun z => sL K (fun u => K.mul (Hc K A B z u v) (Hc K A B z u w)) (allV n)) (allV n) = _
  apply sL_congr K
  intro z
  rw [mul_sL]
  exact sL_congr K _ _ (fun u => pair_sign K A B z u v w (hv.trans hw.symm)) (allV n)

end LibAccCylRegroup

#print axioms LibAccCylRegroup.and3_swap
#print axioms LibAccCylRegroup.ipM_swap13
#print axioms LibAccCylRegroup.pair_sign
#print axioms LibAccCylRegroup.regroup
