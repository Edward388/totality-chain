/-
  ym/R2aSig — T45, G56e-4b5 [T1] (R2a-6): the σ-absorption hypothesis of PConvS from the window size
  S = s + 1 ≥ u/(2x) (x, u > 0) and one polynomial condition:
      sig   M ≥ 0,  u ≤ 2x(s + 1),  0 ≤ u²·(u·M) + x·(u²·N)   ⇒   0 ≤ s·(2M) + (2M + N)
  Lean 4 core only, no axioms.
-/
import ym.R2aPos
import ym.PolyMono

namespace R2aSig

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sig (s M N u x : R) (hM : O.le K.zero M) (hx : YMChain.Pos K O x) (hu : YMChain.Pos K O u)
    (hs : O.le u (K.mul (K.add x x) (K.add s K.one)))
    (halt : O.le K.zero (K.add (K.mul (K.mul u u) (K.mul u M)) (K.mul x (K.mul (K.mul u u) N)))) :
    O.le K.zero (K.add (K.mul s (K.add M M)) (K.add (K.add M M) N)) := by
  have t1 := O.mul_le_mul_right _ _ M hs hM
  have t2 := PolyMono.mul_le_left K O (K.mul u u) _ _ (O.mul_nonneg _ _ hu.1 hu.1) t1
  have t3 := O.add_le_add _ _ _ _ t2 (O.le_refl (K.mul x (K.mul (K.mul u u) N)))
  have t4 := O.le_trans _ _ _ halt t3
  have t5 : O.le K.zero (K.mul (K.mul x (K.mul u u)) (K.add (K.mul s (K.add M M)) (K.add (K.add M M) N))) :=
    O.le_trans _ _ _ t4 (N0Close.le_eq K O _ _ (by lib_ring))
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ hx (B2Box.pos_mul K O _ _ hu hu)) t5

end R2aSig

#print axioms R2aSig.sig
