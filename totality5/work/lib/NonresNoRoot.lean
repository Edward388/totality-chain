/-
  lib/NonresNoRoot.lean — T46 shared library: a non-residue has no square root in the prime field.
  For p = 2m + 1 with m > 0, no zero divisors, 1 ≠ 0 and 1 ≠ −1:
    nonres_no_root   r^p = r, r² = D, D^m = −1 ⇒ False
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtNonres

namespace LibNonresNoRoot
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem nonres_no_root (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one) (k m : Nat) (hm : 0 < m)
    (hk : k = 2 * m) (r D : R) (hr : K.mul r r = D) (hD : pw K D m = K.neg K.one) (hfix : pw K r (k + 1) = r) :
    False := by
  have hD' : pw K r k = K.neg K.one := by
    rw [hk, LibEuler.pw_mul_r, LibSqrtNonres.pw_two, hr, hD]
  have h0 : K.mul (K.add (pw K r k) (K.neg K.one)) r = K.zero := by
    have e : K.mul (K.add (pw K r k) (K.neg K.one)) r = K.add (pw K r (k + 1)) (K.neg r) := by
      show _ = K.add (K.mul (pw K r k) r) (K.neg r)
      generalize pw K r k = u; lib_ring
    rw [e, hfix]; lib_ring
  cases hK _ _ h0 with
  | inl h1 =>
    apply h2
    calc K.one = K.add (pw K r k) (K.neg (K.add (pw K r k) (K.neg K.one))) := by
          generalize pw K r k = u; lib_ring
      _ = K.add (pw K r k) (K.neg K.zero) := by rw [h1]
      _ = K.neg K.one := by rw [hD']; lib_ring
  | inr h1 =>
    apply h10
    have hD0 : D = K.zero := by rw [← hr, h1]; lib_ring
    have hz : pw K D m = K.zero := by
      rw [hD0]
      match m, hm with
      | j + 1, _ => show K.mul (pw K K.zero j) K.zero = K.zero; generalize pw K K.zero j = u; lib_ring
    calc K.one = K.neg (K.neg K.one) := by lib_ring
      _ = K.neg (pw K D m) := by rw [hD]
      _ = K.zero := by rw [hz]; lib_ring

end LibNonresNoRoot

#print axioms LibNonresNoRoot.nonres_no_root
