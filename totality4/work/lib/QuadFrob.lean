/-
  lib/QuadFrob.lean — T46 shared library: the Frobenius on R[√n] (lib/QuadRing.quad) in characteristic p = 2m + 1:
    quad_frob        (a, b)^p = (a^p, b^p · n^m)
    quad_frob_conj   n^m = −1, a^p = a, b^p = b ⇒ (a, b)^p = (a, −b)          (the conjugation)
    quad_fix2        under the same hypotheses ((a, b)^p)^p = (a, b)          (every element lies in F_(p²))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadCharP

namespace LibQuadFrob
open DetChain LibRing LibQuadRing LibQuadCharP

variable {R : Type} (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem quad_frob (m : Nat) (hk : k = 2 * m) (a b : R) :
    pw (quad K n) (a, b) (k + 1) = (pw K a (k + 1), K.mul (pw K b (k + 1)) (pw K n m)) := by
  have hq := char_quad K n k hc
  have hr : pw (quad K n) (K.zero, K.one) (k + 1) = (quad K n).mul (emb K (pw K n m)) (K.zero, K.one) := by
    rw [hk]; exact sqrt_pw K n m
  rw [pair_split K n a b, pair_split K n (pw K a (k + 1)) (K.mul (pw K b (k + 1)) (pw K n m)),
    LibFrob.frob_add (quad K n) k hp hq, LibEuler.mul_pw_r, pw_emb, pw_emb, hr, emb_mul K n]
  generalize emb K (pw K a (k + 1)) = u; generalize emb K (pw K b (k + 1)) = v
  generalize emb K (pw K n m) = w; generalize ((K.zero, K.one) : R × R) = r
  lib_ring

include hp hc in
theorem quad_frob_conj (m : Nat) (hk : k = 2 * m) (hn : pw K n m = K.neg K.one) (a b : R)
    (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) : pw (quad K n) (a, b) (k + 1) = (a, K.neg b) := by
  rw [quad_frob K n k hp hc m hk a b, ha, hb, hn]
  apply Prod.ext
  · rfl
  · show K.mul b (K.neg K.one) = K.neg b; lib_ring

include hp hc in
theorem quad_fix2 (m : Nat) (hk : k = 2 * m) (hn : pw K n m = K.neg K.one) (a b : R)
    (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) :
    pw (quad K n) (pw (quad K n) (a, b) (k + 1)) (k + 1) = (a, b) := by
  have hb' : pw K (K.neg b) (k + 1) = K.neg b := by rw [LibPtFrob.frob_neg K k hp hc, hb]
  rw [quad_frob_conj K n k hp hc m hk hn a b ha hb, quad_frob_conj K n k hp hc m hk hn a (K.neg b) ha hb']
  apply Prod.ext
  · rfl
  · show K.neg (K.neg b) = b; lib_ring

end LibQuadFrob

#print axioms LibQuadFrob.quad_frob
#print axioms LibQuadFrob.quad_frob_conj
#print axioms LibQuadFrob.quad_fix2
