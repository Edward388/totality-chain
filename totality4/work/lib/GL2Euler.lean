/-
  lib/GL2Euler.lean — T46 shared library, cycle 465 (G130): determinant form of the generating function of the GL2 local factor.

  Any commutative ring, A 2×2 (t = tr A, d = det A), u_k = (Pow2.uw t d k).1:
    det_IxA      det(I − xA) = 1 − t x + d x²
    gl2_euler    det(I − xA) · Σ_{k<N} u_k x^k = 1 − u_N x^N + d u_{N−1} x^{N+1}
  (EulerFactor2.gen_u in the language of determinants: truncated form of L_p(s) = det(I − A p^{−s})^{−1} = Σ u_k p^{−ks};
   u_k is the coefficient in A^{k+1} = u_k A − d u_{k−1} I (Pow2) = h_k(α, β) (ContBinet).)
  Lean 4 core only, no axioms.
-/
import lib.Sym3

namespace LibGL2Euler
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPow2 LibEulerSum

variable {R : Type} (K : CRing R)

theorem det_IxA (A : Nat → Nat → R) (x : R) :
    det K 2 (imx K A x) = LibEulerFactor2.F K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) x := by
  rw [det_two]
  show K.add (K.mul (K.add (idM K 0 0) (K.neg (K.mul x (A 0 0)))) (K.add (idM K 1 1) (K.neg (K.mul x (A 1 1)))))
      (K.neg (K.mul (K.add (idM K 0 1) (K.neg (K.mul x (A 0 1)))) (K.add (idM K 1 0) (K.neg (K.mul x (A 1 0)))))) = _
  rw [id00, id11, id01, id10]
  unfold LibEulerFactor2.F; lib_ring

/-- **det(I − xA) Σ_{k<N} u_k x^k = 1 − u_N x^N + d u_{N−1} x^{N+1}.** -/
theorem gl2_euler (A : Nat → Nat → R) (x : R) (N : Nat) :
    let t := K.add (A 0 0) (A 1 1)
    let d := K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))
    K.mul (det K 2 (imx K A x)) (sum (toSemi K) (fun k => K.mul (uw K t d k).1 (pw K x k)) (rng N))
      = K.add (K.add K.one (K.neg (K.mul (uw K t d N).1 (pw K x N)))) (K.mul d (K.mul (uw K t d N).2 (pw K x (N + 1)))) := by
  intro t d
  rw [det_IxA]
  exact LibEulerFactor2.gen_u K t d x N

end LibGL2Euler

#print axioms LibGL2Euler.det_IxA
#print axioms LibGL2Euler.gl2_euler
