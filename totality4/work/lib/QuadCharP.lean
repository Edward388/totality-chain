/-
  lib/QuadCharP.lean — T46 shared library: the quadratic extension R[√n] (lib/QuadRing.quad) inherits the
  characteristic and the powers of embedded elements:
    castN_quad   castN (quad K n) j = emb (castN K j)
    char_quad    castN K (k+1) = 0 ⇒ castN (quad K n) (k+1) = 0
    pw_emb       (emb a)^j = emb (a^j)
    sqrt_pw      r = (0, 1): r^(2m+1) = emb (n^m) · r
    pair_split   (a, b) = emb a + emb b · r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPow
import lib.QuadRing

namespace LibQuadCharP
open DetChain LibRing LibQuadRing

variable {R : Type} (K : CRing R) (n : R)

theorem castN_quad : ∀ j : Nat, castN (quad K n) j = emb K (castN K j)
  | 0 => rfl
  | j + 1 => by
    show (quad K n).add (quad K n).one (castN (quad K n) j) = emb K (K.add K.one (castN K j))
    rw [castN_quad j, emb_add K n, emb_one K n]

theorem char_quad (k : Nat) (hc : castN K (k + 1) = K.zero) : castN (quad K n) (k + 1) = (quad K n).zero := by
  rw [castN_quad, hc]; rfl

theorem pw_emb (a : R) : ∀ j : Nat, pw (quad K n) (emb K a) j = emb K (pw K a j)
  | 0 => rfl
  | j + 1 => by
    show (quad K n).mul (pw (quad K n) (emb K a) j) (emb K a) = emb K (K.mul (pw K a j) a)
    rw [pw_emb a j, emb_mul K n]

theorem sqrt_pw (m : Nat) :
    pw (quad K n) (K.zero, K.one) (2 * m + 1) = (quad K n).mul (emb K (pw K n m)) (K.zero, K.one) := by
  show (quad K n).mul (pw (quad K n) (K.zero, K.one) (2 * m)) (K.zero, K.one) = _
  rw [LibEuler.pw_mul_r, ← pw_emb K n n m]
  have h2 : pw (quad K n) (K.zero, K.one) 2 = emb K n := by
    rw [← emb_sqrt_sq K n]
    show (quad K n).mul ((quad K n).mul (quad K n).one (K.zero, K.one)) (K.zero, K.one) = _
    generalize ((K.zero, K.one) : R × R) = u; lib_ring
  rw [h2]

theorem pair_split (a b : R) : ((a, b) : R × R) = (quad K n).add (emb K a) ((quad K n).mul (emb K b) (K.zero, K.one)) := by
  apply Prod.ext
  · show a = K.add a (K.add (K.mul b K.zero) (K.mul n (K.mul K.zero K.one))); lib_ring
  · show b = K.add K.zero (K.add (K.mul b K.one) (K.mul K.zero K.zero)); lib_ring

end LibQuadCharP

#print axioms LibQuadCharP.castN_quad
#print axioms LibQuadCharP.char_quad
#print axioms LibQuadCharP.pw_emb
#print axioms LibQuadCharP.sqrt_pw
#print axioms LibQuadCharP.pair_split
