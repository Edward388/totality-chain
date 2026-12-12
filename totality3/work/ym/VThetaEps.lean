/-
  ym/VThetaEps — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e3): size of the weight defect.
      sg_le    Σ_{j=u+1}^{u+k} q^j ≤ k·q^{u+1}                    (0 ≤ q ≤ 1)
      defect   0 ≤ [2N,N] − [2N,N+k] ≤ [2N,N]·k·q^{u+1}         (N = k + u, q < 1)
  With q = Q² and k = d + 1, u = N − d − 1 the d-th defect term of VThetaLo.theta_lo is
  ≤ [2N,N]·(d+1)·Q^{2(N−d)}·(m² + (d+1)²)Q^{(d+1)²} and 2(N − d) + (d+1)² = 2N + 1 + d², so the whole error is O(Q^{2N+1}).
  Lean 4 core only, no axioms.
-/
import ym.VThetaErr
import ym.BinAlt
import ym.SmallQ

namespace VThetaEps

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sg_le (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (u : Nat) : ∀ k,
    O.le (QBinomBd.sg K q u k) (K.mul (cN K k) (pwR K q (u + 1)))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.zero = K.mul (cN K 0) (pwR K q (u + 1))
      unfold SU2Char.cN; show K.zero = K.mul K.zero (pwR K q (u + 1)); lib_ring)
  | k + 1 => by
    show O.le (K.add (QBinomBd.sg K q u k) (pwR K q (u + k + 1))) (K.mul (cN K (k + 1)) (pwR K q (u + 1)))
    rw [BinAlt.cN_succ]
    have a := SmallQ.pw_anti K O h1 q hq0 hq1 (u + 1) k
    rw [show u + 1 + k = u + k + 1 by lib_nat] at a
    have s := O.add_le_add _ _ _ _ (sg_le h1 q hq0 hq1 u k) a
    exact O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring))

/-- **weight defect, explicit size** -/
theorem defect (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hne : q ≠ K.one) (k u : Nat) :
    O.le K.zero (K.add (QBinom.G K q (2 * (k + u)) (k + u)) (K.neg (QBinom.G K q (2 * (k + u)) (k + u + k))))
    ∧ O.le (K.add (QBinom.G K q (2 * (k + u)) (k + u)) (K.neg (QBinom.G K q (2 * (k + u)) (k + u + k))))
        (K.mul (QBinom.G K q (2 * (k + u)) (k + u)) (K.mul (cN K k) (pwR K q (u + 1)))) := by
  have g := VThetaErr.wt_gap K O F h1 h10 q hq0 hq1 hne k u
  refine ⟨g.1, O.le_trans _ _ _ g.2 ?_⟩
  have W0 := QBinomBd.G_nn K O h1 q hq0 (2 * (k + u)) (k + u)
  have m := O.mul_le_mul_right _ _ _ (sg_le K O h1 q hq0 hq1 u k) W0
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ (by lib_ring)))

end VThetaEps

#print axioms VThetaEps.sg_le
#print axioms VThetaEps.defect
