/-
  lib/FixPowInv.lean — T46 shared library: elements fixed by a power map a ↦ a^q (q = p^e for F_(p^e)) are closed
  under powers and inverses, in any commutative ring:
    fix_pow   c^q = c ⇒ (c^n)^q = c^n
    fix_inv   c^q = c, c d = 1 ⇒ d^q = d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormH90

namespace LibFixPowInv
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem fix_pow (q : Nat) (c : R) (h : pw K c q = c) (n : Nat) : pw K (pw K c n) q = pw K c n := by
  rw [LibNormFixedFp.pw_comm, h]

theorem fix_inv (q : Nat) (c d : R) (h : pw K c q = c) (hcd : K.mul c d = K.one) : pw K d q = d := by
  have h1 : K.mul c (pw K d q) = K.one := by
    rw [← h, ← LibEuler.mul_pw_r, hcd, LibNegOneSq.pw_one_n]
  calc pw K d q = K.mul (K.mul c d) (pw K d q) := by rw [hcd]; generalize pw K d q = u; lib_ring
    _ = K.mul d (K.mul c (pw K d q)) := by generalize pw K d q = u; lib_ring
    _ = d := by rw [h1]; lib_ring

end LibFixPowInv

#print axioms LibFixPowInv.fix_pow
#print axioms LibFixPowInv.fix_inv
