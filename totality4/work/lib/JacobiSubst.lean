/-
  lib/JacobiSubst.lean — T46 shared library (G1087n): Jacobi's identity at a substituted variable.

  For Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (r ≥ 1; e.g. Y = X⁴):
    jacobi_subst   (Y;Y)_r³ = Σ_{k ≤ 2r+2} (−1)ᵏ (k + (k+1)) Y^{k(k+1)/2}
  (JacobiCube.jacobi_cube transported by the evaluation homomorphism; ev_castN: constants k ↦ k.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiCube
import lib.PentSubst

namespace LibJacobiSubst
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPEval LibThetaSubst LibPentSubst LibJacobiCube

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

theorem ev_castN : ∀ k, ev K r M' Y (castN (tpR K r) k) = castN (tpR K M') k
  | 0 => by
    show ev K r M' Y (tpR K r).zero = (tpR K M').zero
    have h := ev_add K r M' Y (tpR K r).zero (tpR K r).zero
    rw [show (tpR K r).add (tpR K r).zero (tpR K r).zero = (tpR K r).zero by lib_ring] at h
    have h2 : (tpR K M').add (ev K r M' Y (tpR K r).zero) (ev K r M' Y (tpR K r).zero) = ev K r M' Y (tpR K r).zero := h.symm
    calc ev K r M' Y (tpR K r).zero
        = (tpR K M').add ((tpR K M').add (ev K r M' Y (tpR K r).zero) (ev K r M' Y (tpR K r).zero)) ((tpR K M').neg (ev K r M' Y (tpR K r).zero)) := by lib_ring
      _ = (tpR K M').add (ev K r M' Y (tpR K r).zero) ((tpR K M').neg (ev K r M' Y (tpR K r).zero)) := by rw [h2]
      _ = (tpR K M').zero := by lib_ring
  | k + 1 => by
    show ev K r M' Y ((tpR K r).add (tpR K r).one (castN (tpR K r) k)) = (tpR K M').add (tpR K M').one (castN (tpR K M') k)
    rw [ev_add, ev_one, ev_castN k]

include hY in
theorem ev_jterm (hr : 1 ≤ r) (k : Nat) :
    ev K r M' Y ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k)
      ((tpR K r).mul ((tpR K r).add (castN (tpR K r) k) (castN (tpR K r) (k + 1))) (pw (tpR K r) (X K r) (tri (k + 1)))))
    = (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k)
        ((tpR K M').mul ((tpR K M').add (castN (tpR K M') k) (castN (tpR K M') (k + 1))) (pw (tpR K M') Y (tri (k + 1)))) := by
  rw [ev_mul K r M' Y hY, ev_pw K r M' Y hY, ev_neg, ev_one, ev_mul K r M' Y hY, ev_add, ev_castN, ev_castN, ev_pw K r M' Y hY,
    ev_X K r M' Y hY hr]

include hY in
/-- **Jacobi's identity at Y.** -/
theorem jacobi_subst (hr : 1 ≤ r) :
    (tpR K M').mul (qp (tpR K M') Y r) ((tpR K M').mul (qp (tpR K M') Y r) (qp (tpR K M') Y r))
      = sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k)
          ((tpR K M').mul ((tpR K M').add (castN (tpR K M') k) (castN (tpR K M') (k + 1))) (pw (tpR K M') Y (tri (k + 1)))))
          (rng (r + r + 2 + 1)) := by
  have h := congrArg (ev K r M' Y) (jacobi_cube K r)
  rw [ev_mul K r M' Y hY, ev_mul K r M' Y hY, ev_qp K r M' Y hY hr, ev_sum] at h
  rw [h]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun k => ev_jterm K r M' Y hY hr k) _

end LibJacobiSubst

#print axioms LibJacobiSubst.jacobi_subst

#print axioms LibJacobiSubst.ev_castN
#print axioms LibJacobiSubst.ev_jterm
