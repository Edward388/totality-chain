/-
  lib/EulerFactor2.lean — T46 shared library, cycle 437 (G106): generating function of the degree-2 Euler factor (finite version).

  Any commutative ring, t, d, u_k = (Pow2.uw t d k).1, u_{k−1} = (uw t d k).2:
    gen_u    (1 − t x + d x²) · Σ_{k<N} u_k x^k = 1 − u_N x^N + d u_{N−1} x^{N+1}
  (Coefficient recurrence of the local factor (1 − a_p X + p^{k−1} X²)^{−1} = Σ a_{p^k} X^k of a Hecke eigenform, truncated.)
  Lean 4 core only, no axioms.
-/
import lib.SU2

namespace LibEulerFactor2
open DetChain LibRing LibSum LibSemi LibLegSum LibPow2

variable {R : Type} (K : CRing R) (t d x : R)

def F : R := K.add (K.add K.one (K.neg (K.mul t x))) (K.mul d (K.mul x x))

/-- **(1 − tx + dx²) Σ_{k<N} u_k x^k = 1 − u_N x^N + d u_{N−1} x^{N+1}.** -/
theorem gen_u : ∀ N,
    K.mul (F K t d x) (sum (toSemi K) (fun k => K.mul (uw K t d k).1 (pw K x k)) (rng N))
      = K.add (K.add K.one (K.neg (K.mul (uw K t d N).1 (pw K x N)))) (K.mul d (K.mul (uw K t d N).2 (pw K x (N + 1))))
  | 0 => by
    show K.mul (F K t d x) K.zero = K.add (K.add K.one (K.neg (K.mul K.one K.one))) (K.mul d (K.mul K.zero (K.mul K.one x)))
    lib_ring
  | N + 1 => by
    rw [LibDetRankOne.sum_snoc, show K.mul (F K t d x) (K.add (sum (toSemi K) (fun k => K.mul (uw K t d k).1 (pw K x k)) (rng N))
        (K.mul (uw K t d N).1 (pw K x N)))
      = K.add (K.mul (F K t d x) (sum (toSemi K) (fun k => K.mul (uw K t d k).1 (pw K x k)) (rng N)))
        (K.mul (F K t d x) (K.mul (uw K t d N).1 (pw K x N))) by lib_ring, gen_u N]
    show _ = K.add (K.add K.one (K.neg (K.mul (K.add (K.mul t (uw K t d N).1) (K.neg (K.mul d (uw K t d N).2))) (K.mul (pw K x N) x))))
      (K.mul d (K.mul (uw K t d N).1 (K.mul (K.mul (pw K x N) x) x)))
    show K.add (K.add (K.add K.one (K.neg (K.mul (uw K t d N).1 (pw K x N)))) (K.mul d (K.mul (uw K t d N).2 (K.mul (pw K x N) x))))
      (K.mul (K.add (K.add K.one (K.neg (K.mul t x))) (K.mul d (K.mul x x))) (K.mul (uw K t d N).1 (pw K x N))) = _
    generalize (uw K t d N).1 = U
    generalize (uw K t d N).2 = V
    generalize pw K x N = P
    lib_ring

end LibEulerFactor2

#print axioms LibEulerFactor2.gen_u
