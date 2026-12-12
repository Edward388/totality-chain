/-
  ym/VQuadU — T45, G56e-4b5f (a): a quadratic in u ∈ [0, 1] from its Bernstein coefficients:
      P0 + u·P2 + u²·P4 = P0(1−u)² + (2P0 + P2)·u(1−u) + (P0 + P2 + P4)·u²,
  so 0 ≤ P0, 2P0 + P2, P0 + P2 + P4 ⇒ 0 ≤ P0 + u·P2 + u²·P4.  (Used with u = v², v = Z^t, for the pair coefficients.)
  Lean 4 core only, no axioms.
-/
import ym.VCond
import ym.B2Box
import ym.N0Close

namespace VQuadU

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem quad_nn (u P0 P2 P4 : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one)
    (h0 : O.le K.zero P0) (h1 : O.le K.zero (K.add (K.add P0 P0) P2)) (h2 : O.le K.zero (K.add (K.add P0 P2) P4)) :
    O.le K.zero (K.add (K.add P0 (K.mul u P2)) (K.mul (K.mul u u) P4)) := by
  have w := B2Box.sub_nn K O _ _ hu1
  have t0 := O.mul_nonneg _ _ h0 (O.mul_nonneg _ _ w w)
  have t1 := O.mul_nonneg _ _ h1 (O.mul_nonneg _ _ hu0 w)
  have t2 := O.mul_nonneg _ _ h2 (O.mul_nonneg _ _ hu0 hu0)
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t0 t1) t2
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

end VQuadU

#print axioms VQuadU.quad_nn
