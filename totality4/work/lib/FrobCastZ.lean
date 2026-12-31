/-
  lib/FrobCastZ.lean — T46 shared library (G1607): elements of the prime field are fixed by Frobenius.
  K a commutative ring with p·1 = 0, p = p1 + 1 prime.

    neg_pw         (−x)^p = −(x^p)          (x^p + (−x)^p = (x − x)^p = 0)
    castN_frob     (n·1)^p = n·1
    castZ_frob     (castZ a)^p = castZ a
    castZ_frob_e   (castZ a)^(p^e) = castZ a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Frob
import lib.CastZ

namespace LibFrobCastZ
open DetChain LibRing

variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)

theorem pw_zero_succ (n : Nat) : pw K K.zero (n + 1) = K.zero := by
  show K.mul (pw K K.zero n) K.zero = K.zero; generalize pw K K.zero n = a; lib_ring

include hp hc in
theorem neg_pw (x : R) : pw K (K.neg x) (p1 + 1) = K.neg (pw K x (p1 + 1)) := by
  have e := LibFrob.frob_add K p1 hp hc x (K.neg x)
  rw [show K.add x (K.neg x) = K.zero by lib_ring, pw_zero_succ] at e
  rw [show pw K (K.neg x) (p1 + 1) = K.add (K.add (pw K x (p1 + 1)) (pw K (K.neg x) (p1 + 1))) (K.neg (pw K x (p1 + 1))) by
      generalize pw K x (p1 + 1) = a; generalize pw K (K.neg x) (p1 + 1) = b; lib_ring, ← e]
  generalize pw K x (p1 + 1) = a; lib_ring

include hp hc in
theorem castN_frob : ∀ n, pw K (castN K n) (p1 + 1) = castN K n
  | 0 => pw_zero_succ K p1
  | n + 1 => by
    show pw K (K.add K.one (castN K n)) (p1 + 1) = K.add K.one (castN K n)
    rw [LibFrob.frob_add K p1 hp hc, castN_frob n, LibFermat.pw_one]

include hp hc in
theorem castZ_frob : ∀ a : Int, pw K (castZ K a) (p1 + 1) = castZ K a
  | .ofNat n => castN_frob K p1 hp hc n
  | .negSucc n => by
    show pw K (K.neg (castN K (n + 1))) (p1 + 1) = K.neg (castN K (n + 1))
    rw [neg_pw K p1 hp hc, castN_frob K p1 hp hc]

include hp hc in
theorem castZ_frob_e (a : Int) : ∀ e, pw K (castZ K a) ((p1 + 1) ^ e) = castZ K a
  | 0 => by show K.mul K.one (castZ K a) = castZ K a; generalize castZ K a = x; lib_ring
  | e + 1 => by
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl, LibEuler.pw_mul_r, castZ_frob_e a e, castZ_frob K p1 hp hc]

end LibFrobCastZ

#print axioms LibFrobCastZ.neg_pw
#print axioms LibFrobCastZ.castN_frob
#print axioms LibFrobCastZ.castZ_frob
#print axioms LibFrobCastZ.castZ_frob_e

#print axioms LibFrobCastZ.pw_zero_succ
