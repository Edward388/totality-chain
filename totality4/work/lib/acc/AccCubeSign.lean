/-
  lib/acc/AccCubeSign.lean — T46 shared library, P vs NP cell 5' (round 1571, route F1 step 5a). The cube identity in
  signed form, over any commutative ring. pS g m t is the product of sgn (g corner) over the 2^m corners that change
  the coordinates below m. Then sgn (xs g m t) = pS g m t (sgn_xs), and with cube_gip (AccGipCube) the product of the
  signs of GIP_{K+1} over the 2^(K+1) block corners spanned by x0, x1 is sgn (gipD x0 x1 K r) (cube_sign). This is
  the cube product averaged in the Babai–Nisan–Szegedy bound; its average is gip_bias (AccGipBias).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGipCube
import lib.acc.AccGipBias
namespace LibAccCubeSign
set_option autoImplicit false
open DetChain
open LibAccNofCube (upd sel)
open LibAccGipCube (xs partG gipD cube_gip)
open LibAccGipW5 (gip)
open LibAccGipBias (sgn sgn_xor)

variable {R : Type} (K : CRing R)

/-- the product of the corner signs. -/
def pS (g : (Nat → Bool) → Bool) : Nat → (Nat → Bool) → R
  | 0, t => sgn K (g t)
  | m + 1, t => K.mul (pS g m (upd t m false)) (pS g m (upd t m true))

/-- **sgn_xs**: the sign of the corner XOR is the product of the corner signs. -/
theorem sgn_xs (g : (Nat → Bool) → Bool) : ∀ m t, sgn K (xs g m t) = pS K g m t
  | 0, _ => rfl
  | m + 1, t => by
    show sgn K (xor (xs g m (upd t m false)) (xs g m (upd t m true))) = K.mul (pS K g m (upd t m false)) (pS K g m (upd t m true))
    rw [sgn_xor, sgn_xs g m, sgn_xs g m]

/-- **cube_sign**: the product of the GIP signs over the block corners is the sign of the GIP of the differences. -/
theorem cube_sign (x0 x1 : Nat → Bool) (Kp : Nat) (t : Nat → Bool) (r : Nat) :
    pS K (fun s => gip (sel (partG Kp) x0 x1 s) Kp r) (Kp + 1) t = sgn K (gipD x0 x1 Kp r) := by
  rw [← sgn_xs, cube_gip]

end LibAccCubeSign

#print axioms LibAccCubeSign.sgn_xs
#print axioms LibAccCubeSign.cube_sign
