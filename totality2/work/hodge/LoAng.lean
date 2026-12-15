/-
  hodge/LoAng.lean — HODGE goal HC-T1c-f2c (iv) (lower/lower injectivity, from the angle to the cross term): for
  two lines of the lower-chart form z = [c conj a : Dd], w = [c' conj b : Dd'] (hodge/P1OctMap.loL has c = 2m,
  Dd = 2|q|² + 2 − 2m) with |z|², |w|² <= 8, an angle bound AngleLeN z w f (f >= 0) gives
    Y_i = c a_i Dd' − c' b_i Dd,
  via hodge/AngW2.ang_wedge (2|wedge|² <= f² |z|² |w|², |wedge|² = Y1² + Y2²) and (|x| + |y|)² <= 2(x² + y²);
  so (|Y1| + |Y2|)² <= 64 f².
    wedge_val   |z0 w1 − z1 w0|² = Y1² + Y2²
    l1_l2       (|x| + |y|)² <= 2 (x² + y²)
    lo_ang      the statement
  Lean 4 core plus hodge/AngW2, hodge/LoClamp. Proofs by hand.
-/
import hodge.AngW2
import hodge.LoClamp

namespace LoAng
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing AngleW AngW2 QAbs LoClamp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem wedge_val (c a1 a2 Dd c' b1 b2 Dd' : Q) :
    gnorm2 (gsub (gmul (gscale c (gconj (a1, a2))) (Dd', zeroQ)) (gmul (Dd, zeroQ) (gscale c' (gconj (b1, b2)))))
      = A (M (A (M (M c a1) Dd') (N (M (M c' b1) Dd))) (A (M (M c a1) Dd') (N (M (M c' b1) Dd))))
          (M (A (M (M c a2) Dd') (N (M (M c' b2) Dd))) (A (M (M c a2) Dd') (N (M (M c' b2) Dd)))) := by
  show A (M (A (A (M (M c a1) Dd') (N (M (M c (N a2)) ratR.zero))) (N (A (M Dd (M c' b1)) (N (M ratR.zero (M c' (N b2)))))))
          (A (A (M (M c a1) Dd') (N (M (M c (N a2)) ratR.zero))) (N (A (M Dd (M c' b1)) (N (M ratR.zero (M c' (N b2))))))))
      (M (A (A (M (M c a1) ratR.zero) (M (M c (N a2)) Dd')) (N (A (M Dd (M c' (N b2))) (M ratR.zero (M c' b1)))))
          (A (A (M (M c a1) ratR.zero) (M (M c (N a2)) Dd')) (N (A (M Dd (M c' (N b2))) (M ratR.zero (M c' b1)))))) = _
  lib_ring

theorem nn_eq' (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- (|x| + |y|)² <= 2 (x² + y²). -/
theorem l1_l2 (x y : Q) : ratPos.nn (A (M T2 (A (M x x) (M y y))) (N (M (A (absQ x) (absQ y)) (A (absQ x) (absQ y))))) := by
  have ex : M (absQ x) (absQ x) = M x x := abs_sq x
  have ey : M (absQ y) (absQ y) = M y y := abs_sq y
  rw [← ex, ← ey]
  generalize absQ x = u
  generalize absQ y = v
  have e : A (M T2 (A (M u u) (M v v))) (N (M (A u v) (A u v))) = M (A u (N v)) (A u (N v)) := by lib_ring
  rw [e]
  exact ratPos.nn_sq _

theorem gn_nn (a : GQ) : ratPos.nn (gnorm2 a) := by
  show ratPos.nn (A (M a.1 a.1) (M a.2 a.2))
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **The cross term of two close lower-chart lines is small**: (|Y1| + |Y2|)² <= 64 f². -/
theorem lo_ang (c a1 a2 Dd c' b1 b2 Dd' f : Q)
    (hz : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale c (gconj (a1, a2)))) (gnorm2 (Dd, zeroQ))))))
    (hw : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N (A (gnorm2 (gscale c' (gconj (b1, b2)))) (gnorm2 (Dd', zeroQ))))))
    (h : AngleLeN [gscale c (gconj (a1, a2)), (Dd, zeroQ)] [gscale c' (gconj (b1, b2)), (Dd', zeroQ)] f) :
    ratPos.nn (A (M (M (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (M f f)) (N (M (A (absQ (A (M (M c a1) Dd') (N (M (M c' b1) Dd)))) (absQ (A (M (M c a2) Dd') (N (M (M c' b2) Dd))))) (A (absQ (A (M (M c a1) Dd') (N (M (M c' b1) Dd)))) (absQ (A (M (M c a2) Dd') (N (M (M c' b2) Dd)))))))) := by
  have hwg := ang_wedge _ _ _ _ f h
  rw [wedge_val] at hwg
  have hL := l1_l2 (A (M (M c a1) Dd') (N (M (M c' b1) Dd))) (A (M (M c a2) Dd') (N (M (M c' b2) Dd)))
  have hZ := ratPos.nn_add _ _ (gn_nn (gscale c (gconj (a1, a2)))) (gn_nn (Dd, zeroQ))
  have hW := ratPos.nn_add _ _ (gn_nn (gscale c' (gconj (b1, b2)))) (gn_nn (Dd', zeroQ))
  generalize A (gnorm2 (gscale c (gconj (a1, a2)))) (gnorm2 (Dd, zeroQ)) = Z at hz hwg hZ
  generalize A (gnorm2 (gscale c' (gconj (b1, b2)))) (gnorm2 (Dd', zeroQ)) = W at hw hwg hW
  generalize A (M (A (M (M c a1) Dd') (N (M (M c' b1) Dd))) (A (M (M c a1) Dd') (N (M (M c' b1) Dd))))
    (M (A (M (M c a2) Dd') (N (M (M c' b2) Dd))) (A (M (M c a2) Dd') (N (M (M c' b2) Dd)))) = Y at hwg hL
  generalize M (A (absQ (A (M (M c a1) Dd') (N (M (M c' b1) Dd)))) (absQ (A (M (M c a2) Dd') (N (M (M c' b2) Dd))))) (A (absQ (A (M (M c a1) Dd') (N (M (M c' b1) Dd)))) (absQ (A (M (M c a2) Dd') (N (M (M c' b2) Dd))))) = X2 at hL ⊢
  have hf := ratPos.nn_sq f
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩
  have h8 : ratPos.nn (A (A T2 T2) (A T2 T2)) := ratPos.nn_add _ _ (ratPos.nn_add _ _ t2 t2) (ratPos.nn_add _ _ t2 t2)
  exact nn_eq' _ (A (A (A (A (M T2 Y) (N X2)) (A (M (M f f) (M Z W)) (N (M T2 Y))))
      (M (M (M f f) (A (A (A T2 T2) (A T2 T2)) (N Z))) W)) (M (M (M f f) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (N W))))
    (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hL hwg) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hf hz) hW))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hf h8) hw))

end LoAng

#print axioms LoAng.wedge_val
#print axioms LoAng.l1_l2
#print axioms LoAng.gn_nn
#print axioms LoAng.nn_eq'
#print axioms LoAng.lo_ang
