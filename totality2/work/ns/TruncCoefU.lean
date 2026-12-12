/-
  ns/TruncCoefU.lean — T37 cycle 1822 (goal G857e): the time-uniform mode-by-mode Cauchy bound. For a weight
  c ≥ 0 (c = ν² in TruncUniform) and Q = νZ + hν²A of differences on the coarse list L:
    coef_u   c·Q(u − v)(n) ≤ X and c·Q(w − v)(n) ≤ X  ⇒  c·ν·w_r·|u_r(n) − w_r(n)|² ≤ 4X   (r ∈ L)
  With TruncUniform (X = iR·κ·2Q₂(0), v the coarse R-scheme, u, w restrictions of two fine truncations) every low
  Fourier coefficient of the fine truncations is Cauchy with modulus O(1/R²) uniformly for all times n.
  Lean 4 core plus ns/TruncCoef, ns/TruncTri.
-/
import ns.TruncCoef

namespace TruncCoefU
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem coef_u (ν h c X : R) (hν : O.nn ν) (hh : O.nn h) (hc : O.nn c) (kz : I → Mode) (L : List I)
    (u v w : Nat → I → V3 R) (n : Nat) (r : I) (hr : r ∈ L)
    (h1 : Le K O.toCone (K.mul c (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) n)) X)
    (h2 : Le K O.toCone (K.mul c (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) n)) X) :
    Le K O.toCone (K.mul c (K.mul ν (K.mul (wt K kz r) (dot3 K (dF K (u n) (w n) r) (dF K (u n) (w n) r)))))
      (K.mul (K.mul (two' K) (two' K)) X) := by
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have a := le_mul_nn K O.toCone c _ _ hc
    (TruncCoef.coef_le K O ν h hν hh kz L (fun t => dF K (u t) (w t)) n r hr)
  have b := le_mul_nn K O.toCone c _ _ hc (TruncTri.tri_Q K O ν h hν hh kz L u v w n)
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (two' K) _ _ n2 h1) (le_mul_nn K O.toCone (two' K) _ _ n2 h2)
  refine le_trans' K O.toCone _ _ _ a (le_trans' K O.toCone _ _ _ b (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)))
  · show K.add (K.mul c (K.add (K.mul (K.add K.one K.one) (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) n))
        (K.mul (K.add K.one K.one) (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) n)))) K.zero
      = K.add (K.mul (K.add K.one K.one) (K.mul c (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) n)))
        (K.mul (K.add K.one K.one) (K.mul c (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) n)))
    generalize Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) n = P
    generalize Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) n = P'
    lib_ring
  · show K.add (K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) X)) K.zero
      = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) X
    lib_ring

end Gen
end TruncCoefU

#print axioms TruncCoefU.coef_u
