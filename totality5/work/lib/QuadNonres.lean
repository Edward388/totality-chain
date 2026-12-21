/-
  lib/QuadNonres.lean — T46 shared library: the discriminant of an element of degree 2 is a non-residue of the prime
  field. For p = 2m + 1, no zero divisors, c^(p²) = c and δ = c − c^p:
    delta_pow      δ ≠ 0 ⇒ δ^(p−1) = −1
    disc_nonres    δ ≠ 0 ⇒ (δ²)^m = −1                  (Euler's criterion: D is not a square in F_p)
    disc_nonres'   c^p ≠ c ⇒ (δ²)^m = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadDelta

namespace LibQuadNonres
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem delta_pow (hK : NoZD K) (c : R) (h : pw K (pw K c (k + 1)) (k + 1) = c)
    (hd : sub K c (pw K c (k + 1)) ≠ K.zero) : pw K (sub K c (pw K c (k + 1))) k = K.neg K.one := by
  apply LibFermatRing.cancel_r K hK _ _ _ hd
  have e := LibQuadDelta.delta_frob K k hp hc c h
  show pw K (sub K c (pw K c (k + 1))) (k + 1) = _
  rw [e]; generalize sub K c (pw K c (k + 1)) = u; lib_ring

include hp hc in
/-- **The discriminant δ² is a non-residue: (δ²)^m = −1 for p = 2m + 1.** -/
theorem disc_nonres (hK : NoZD K) (m : Nat) (hk : k = 2 * m) (c : R) (h : pw K (pw K c (k + 1)) (k + 1) = c)
    (hd : sub K c (pw K c (k + 1)) ≠ K.zero) :
    pw K (K.mul (sub K c (pw K c (k + 1))) (sub K c (pw K c (k + 1)))) m = K.neg K.one := by
  have e0 := delta_pow K k hp hc hK c h hd
  have e : pw K (sub K c (pw K c (k + 1))) (2 * m) = K.neg K.one := by rw [← hk]; exact e0
  rw [LibEuler.pw_mul_r] at e
  rw [← e]
  show _ = pw K (K.mul (K.mul K.one (sub K c (pw K c (k + 1)))) (sub K c (pw K c (k + 1)))) m
  rw [show K.mul K.one (sub K c (pw K c (k + 1))) = sub K c (pw K c (k + 1)) by
    generalize sub K c (pw K c (k + 1)) = u; lib_ring]

include hp hc in
theorem disc_nonres' (hK : NoZD K) (m : Nat) (hk : k = 2 * m) (c : R) (h : pw K (pw K c (k + 1)) (k + 1) = c)
    (hne : pw K c (k + 1) ≠ c) :
    pw K (K.mul (sub K c (pw K c (k + 1))) (sub K c (pw K c (k + 1)))) m = K.neg K.one :=
  disc_nonres K k hp hc hK m hk c h (fun h0 => hne (by
    have e : pw K c (k + 1) = K.add (K.neg (sub K c (pw K c (k + 1)))) c := by
      show _ = K.add (K.neg (K.add c (K.neg (pw K c (k + 1))))) c
      generalize pw K c (k + 1) = u; lib_ring
    rw [e, h0]; lib_ring))

end LibQuadNonres

#print axioms LibQuadNonres.delta_pow
#print axioms LibQuadNonres.disc_nonres
#print axioms LibQuadNonres.disc_nonres'
