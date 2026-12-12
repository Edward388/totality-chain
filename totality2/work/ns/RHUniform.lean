/-
  ns/RHUniform.lean — T37 cycle 1846 (goal G858c): the two-parameter (truncation R, step k) comparison, uniform in
  time, over an ordered ring. Qe(u, v) = νZ(u − v) + kν²A(u − v) on the coarse modes L:
    qe_symm     Qe(u, v) = Qe(v, u)
    rh_combine  ν²·Qe(u, v) ≤ X and Qe(w, v) ≤ Y  ⇒  ν²·Qe(u, w) ≤ 2X + 2ν²Y      (QeTri.qe_tri)
  With u = the restriction of the fine (l, k) scheme at time 2n, v = the coarse (L, k) scheme at 2n (TruncUniform:
  X = iR·κ·2Q₂(0)) and w = the coarse (L, 2k) scheme at n (StepUniformS: Y = Qe(w_0, v_0) + (1 + k)k²C·c), the
  restricted fine scheme and the coarse 2k-scheme stay within 2X + 2ν²Y for all times: the convergence in (R, k) is
  uniform on the whole time axis for small data.
  Lean 4 core plus ns/QeTri.
-/
import ns.QeTri

namespace RHUniform
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem lsum_symm (μ : I → R) (u v : I → V3 R) : ∀ L : List I,
    lsum K (fun r => K.mul (μ r) (dot3 K (dF K u v r) (dF K u v r))) L
      = lsum K (fun r => K.mul (μ r) (dot3 K (dF K v u r) (dF K v u r))) L
  | [] => rfl
  | p :: L => by
    show K.add (K.mul (μ p) (K.add (K.add
        (K.mul (K.add (u p).x (K.neg (v p).x)) (K.add (u p).x (K.neg (v p).x)))
        (K.mul (K.add (u p).y (K.neg (v p).y)) (K.add (u p).y (K.neg (v p).y))))
        (K.mul (K.add (u p).z (K.neg (v p).z)) (K.add (u p).z (K.neg (v p).z)))))
      (lsum K (fun r => K.mul (μ r) (dot3 K (dF K u v r) (dF K u v r))) L)
      = K.add (K.mul (μ p) (K.add (K.add
        (K.mul (K.add (v p).x (K.neg (u p).x)) (K.add (v p).x (K.neg (u p).x)))
        (K.mul (K.add (v p).y (K.neg (u p).y)) (K.add (v p).y (K.neg (u p).y))))
        (K.mul (K.add (v p).z (K.neg (u p).z)) (K.add (v p).z (K.neg (u p).z)))))
      (lsum K (fun r => K.mul (μ r) (dot3 K (dF K v u r) (dF K v u r))) L)
    rw [lsum_symm μ u v L]
    lib_ring

theorem qe_symm (ν k : R) (L : List I) (kz : I → Mode) (u v : I → V3 R) :
    Qe K ν k L kz u v = Qe K ν k L kz v u := by
  show K.add (K.mul ν (lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u v r) (dF K u v r))) L))
      (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u v r) (dF K u v r))) L))
    = K.add (K.mul ν (lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K v u r) (dF K v u r))) L))
      (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K v u r) (dF K v u r))) L))
  rw [lsum_symm K (wt K kz) u v L, lsum_symm K (fun r => K.mul (wt K kz r) (wt K kz r)) u v L]

theorem rh_combine (ν k X Y : R) (hν : O.nn ν) (hk : O.nn k) (L : List I) (kz : I → Mode) (u v w : I → V3 R)
    (hX : Le K O.toCone (K.mul (K.mul ν ν) (Qe K ν k L kz u v)) X) (hY : Le K O.toCone (Qe K ν k L kz w v) Y) :
    Le K O.toCone (K.mul (K.mul ν ν) (Qe K ν k L kz u w))
      (K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) Y))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have t := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (QeTri.qe_tri K O ν k hν hk L kz u v w)
  rw [qe_symm K ν k L kz v w] at t
  have y := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) hY
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two hX) (le_mul_nn K O.toCone _ _ _ two y)
  refine le_trans' K O.toCone _ _ _ t (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ s)
  generalize Qe K ν k L kz u v = A
  generalize Qe K ν k L kz w v = B
  lib_ring

end Gen
end RHUniform

#print axioms RHUniform.lsum_symm
#print axioms RHUniform.qe_symm
#print axioms RHUniform.rh_combine
