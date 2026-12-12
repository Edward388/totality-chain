/-
  ns/TruncCoef.lean — T37 cycle 1792 (goal G852m): the truncation Cauchy modulus mode by mode. For a mode r of the
  coarse list L and Q = νZ + hν²A of a difference d:
    coef_le     r ∈ L  ⇒  ν·(w_r·|d_r|²) ≤ Q(d)
    trunc_coef  ν^T·Q(u − v) ≤ ε, ν^T·Q(w − v) ≤ ε  ⇒  ν^T·ν·w_r·|u_r(T) − w_r(T)|² ≤ 4ε
  With TruncEps (ε = 1/(j+1)) and TruncTri: every low Fourier coefficient of the restricted fine truncations is
  Cauchy with an explicit modulus (uniform in the fine truncations), the truncation analogue of DyadicCoef.
  Lean 4 core plus ns/TruncTri, ns/DyadicCoef (term_le).
-/
import ns.TruncTri
import ns.DyadicCoef

namespace TruncCoef
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem coef_le (ν h : R) (hν : O.nn ν) (hh : O.nn h) (kz : I → Mode) (L : List I) (d : Nat → I → V3 R) (T : Nat)
    (r : I) (hr : r ∈ L) :
    Le K O.toCone (K.mul ν (K.mul (wt K kz r) (dot3 K (d T r) (d T r))))
      (Q K ν h (fun t => Zl K kz L (d t)) (fun t => Al K kz L (d t)) T) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  have t1 := DyadicCoef.term_le K O (fun p => K.mul (wt K kz p) (dot3 K (d T p) (d T p)))
    (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) L r hr
  have t2 := le_mul_nn K O.toCone ν _ _ hν t1
  refine le_trans' K O.toCone _ _ _ t2 ⟨K.mul (K.mul h (K.mul ν ν)) (Al K kz L (d T)),
    O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
      (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L), rfl⟩

theorem trunc_coef (ν h eps : R) (hν : O.nn ν) (hh : O.nn h) (kz : I → Mode) (L : List I) (u v w : Nat → I → V3 R)
    (T : Nat) (r : I) (hr : r ∈ L)
    (h1 : Le K O.toCone (K.mul (pwr K ν T)
      (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) T)) eps)
    (h2 : Le K O.toCone (K.mul (pwr K ν T)
      (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) T)) eps) :
    Le K O.toCone (K.mul (pwr K ν T) (K.mul ν (K.mul (wt K kz r) (dot3 K (dF K (u T) (w T) r) (dF K (u T) (w T) r)))))
      (K.mul (K.mul (two' K) (two' K)) eps) :=
  le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (EnstGronwall.pwr_nn K O ν hν T)
      (coef_le K O ν h hν hh kz L (fun t => dF K (u t) (w t)) T r hr))
    (TruncTri.tri_eps K O ν h eps hν hh kz L u v w T h1 h2)

end Gen
end TruncCoef

#print axioms TruncCoef.coef_le
#print axioms TruncCoef.trunc_coef
