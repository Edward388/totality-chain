/-
  lib/acc/AccCylStep.lean — T46 shared library, P vs NP cell 5' (round 1583, route F1 step 8a). One cylinder
  removal for a three-player sum, over any commutative ring with a positive cone. For lists lZ, lU, lV, a cylinder
  C(u, z) with C^2 <= 1 and any H(z, u, v),
    (sum_z sum_u C(u,z) * sum_v H(z,u,v))^2 <= |lZ| * sum_z |lU| * sum_u sum_v sum_w H(z,u,v) * H(z,u,w)     (cyl_step)
  With H(z,u,v) = A(u,v) * B(v,z) * (-1)^GIP(z,u,v) this is the first Cauchy–Schwarz step of Babai–Nisan–Szegedy for a
  cylinder intersection A(u,v) B(v,z) C(u,z): the C factor is squared away and v is doubled to (v, w).
  Proof: one_remove with weight 1 over z, then disc_step over u for each z (sB_pr, sC_pr, sL_le, mul_le, cnt_nn).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGip3Sum
namespace LibAccCylStep
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccLindseyRect (sL_le)
open LibAccDiscIter (le_trans' mul_le)
open LibAccRectSum (cnt_nn)

variable {R : Type} (K : CRing R)

/-- **cyl_step**: squaring away the cylinder C(u, z) of a three-player sum. -/
theorem cyl_step {Z U V : Type} (P : Pos K) (C : U → Z → R) (hC : ∀ u z, P.nn (sub K K.one (K.mul (C u z) (C u z))))
    (H : Z → U → V → R) (lZ : List Z) (lU : List U) (lV : List V) :
    P.nn (sub K
      (K.mul (cnt K lZ) (sL K (fun z => K.mul (cnt K lU)
        (sL K (fun u => sL K (fun v => sL K (fun w => K.mul (H z u v) (H z u w)) lV) lV) lU)) lZ))
      (K.mul (sL K (fun z => sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU) lZ)
             (sL K (fun z => sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU) lZ))) := by
  have hone : ∀ z : Z, P.nn (sub K K.one (K.mul ((fun _ => K.one) z) ((fun _ => K.one) z))) := by
    intro z
    have e : sub K K.one (K.mul ((fun _ : Z => K.one) z) ((fun _ : Z => K.one) z)) = K.zero := by
      show sub K K.one (K.mul K.one K.one) = K.zero
      lib_ring
    rw [e]; exact P.nn_zero
  have h1 := one_remove K P (fun _ => K.one) (fun z => sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU) hone lZ
  rw [sB_pr, sC_pr] at h1
  have e1 : sL K (fun z => K.mul ((fun _ : Z => K.one) z) (sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU)) lZ
      = sL K (fun z => sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU) lZ :=
    sL_congr K _ _ (fun z => by show K.mul K.one _ = _; lib_ring) lZ
  rw [e1] at h1
  have h2 : P.nn (sub K
      (sL K (fun z => K.mul (cnt K lU) (sL K (fun u => sL K (fun v => sL K (fun w => K.mul (H z u v) (H z u w)) lV) lV) lU)) lZ)
      (sL K (fun z => K.mul (sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU)
                            (sL K (fun u => K.mul (C u z) (sL K (H z u) lV)) lU)) lZ)) :=
    sL_le K P _ _ (fun z => disc_step K P (fun u => C u z) (fun u => hC u z) (H z) lU lV) lZ
  have h3 := mul_le K P (cnt K lZ) _ _ (cnt_nn K P lZ) h2
  exact le_trans' K P _ _ _ h1 h3

end LibAccCylStep

#print axioms LibAccCylStep.cyl_step
