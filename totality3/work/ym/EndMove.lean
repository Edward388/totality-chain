/-
  ym/EndMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-3): the number J of ym/TwoSide by the diagonal.
  In the opposite move the starts y, z stay and the ends go to y' = y z* y and z' = z y* z.
    am2       2 a b ≤ p q + p' q' when a² ≤ p p' and b² ≤ q q'
    diag      Σ ν V(y,y') V(z,z') ≤ J Z with 2 J = 1 + J', when V(x,y)² ≤ V(x,x) V(y,y) and Σ ν V(y',y') V(z',z') ≤ J' Z
    cube      y' z'* = (y z*)³ for unit quaternions: the ratio ω of the ends goes to ω³
    back      y' = ω y and z' = ω* z
  So J' compares the measure of the pairs (ω, y) with that of (ω³, ω y).  Near ω = 1 the third power expands volumes, which would give
  J' ≤ 1 for pairs in small cells (an estimate, not proved here).
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.TwoSide

namespace EndMove

open YMChain QBinom UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem am2 (rt : Rt K O) (a b p p' q q' : R) (p0 : O.le K.zero p) (p0' : O.le K.zero p') (q0 : O.le K.zero q) (q0' : O.le K.zero q')
    (ha : O.le (K.mul a a) (K.mul p p')) (hb : O.le (K.mul b b) (K.mul q q')) :
    O.le (K.add (K.mul a b) (K.mul a b)) (K.add (K.mul p q) (K.mul p' q')) := by
  refine rt _ _ (nn_add K O _ _ (O.mul_nonneg _ _ p0 q0) (O.mul_nonneg _ _ p0' q0')) ?_
  have m := to_sub K O _ _ (PlaqMove.mul_sq K O _ _ _ _ (sq0 K O a) (O.mul_nonneg _ _ q0 q0') ha hb)
  have m2 := nn_add K O _ _ m m
  refine of_cert K O _ _ _ (nn_add K O _ _ (sq0 K O (K.add (K.mul p q) (K.neg (K.mul p' q')))) (nn_add K O _ _ m2 m2)) ?_
  lib_ring

section
variable {A : Type} (V : A → A → R) (ν : A × A → R) (m m' : A × A → A) (L : List (A × A))

/-- **J by the diagonal** -/
theorem diag (rt : Rt K O) (n0 : ∀ p, O.le K.zero (ν p)) (V0 : ∀ x y, O.le K.zero (V x y)) (pd : ∀ x y, O.le (K.mul (V x y) (V x y)) (K.mul (V x x) (V y y))) (J J' : R)
    (hJ : K.add J J = K.add K.one J')
    (h : O.le (sm K (fun p => K.mul (ν p) (K.mul (V (m p) (m p)) (V (m' p) (m' p)))) L) (K.mul J' (sm K (fun p => K.mul (ν p) (K.mul (V p.1 p.1) (V p.2 p.2))) L))) :
    O.le (sm K (fun p => K.mul (ν p) (K.mul (V p.1 (m p)) (V p.2 (m' p)))) L) (K.mul J (sm K (fun p => K.mul (ν p) (K.mul (V p.1 p.1) (V p.2 p.2))) L)) := by
  refine CurlMove.half K O _ _ ?_
  have t := sm_mo K O (fun p => K.add (K.mul (ν p) (K.mul (V p.1 (m p)) (V p.2 (m' p)))) (K.mul (ν p) (K.mul (V p.1 (m p)) (V p.2 (m' p)))))
    (fun p => K.add (K.mul (ν p) (K.mul (V p.1 p.1) (V p.2 p.2))) (K.mul (ν p) (K.mul (V (m p) (m p)) (V (m' p) (m' p))))) L (fun p _ =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (n0 p) (to_sub K O _ _ (am2 K O rt _ _ _ _ _ _ (V0 _ _) (V0 _ _) (V0 _ _) (V0 _ _) (pd p.1 (m p)) (pd p.2 (m' p))))) (by lib_ring))
  rw [sm_ad, sm_ad] at t
  refine O.le_trans _ _ _ t ?_
  generalize sm K (fun p => K.mul (ν p) (K.mul (V p.1 p.1) (V p.2 p.2))) L = z at h ⊢
  have e : K.add (K.mul J z) (K.mul J z) = K.add z (K.mul J' z) := by
    have a : K.add (K.mul J z) (K.mul J z) = K.mul (K.add J J) z := by lib_ring
    rw [a, hJ]
    lib_ring
  rw [e]
  refine of_cert K O _ _ _ (to_sub K O _ _ h) ?_
  lib_ring

end

/-! ## the ends in SU(2) -/

/-- the end of the opposite move -/
def ev (y z : H4 R) : H4 R := qm K (qm K y (qc K z)) y

/-- **the ratio of the ends** -/
theorem cube (y z : H4 R) : qm K (ev K y z) (qc K (ev K z y)) = qm K (qm K (qm K y (qc K z)) (qm K y (qc K z))) (qm K y (qc K z)) := by
  unfold ev
  repeat rw [qc_qm]
  rw [TorusComb.qcc]
  repeat rw [qm_assoc]

theorem back (y z : H4 R) : ev K y z = qm K (qm K y (qc K z)) y ∧ ev K z y = qm K (qc K (qm K y (qc K z))) z := by
  refine ⟨rfl, ?_⟩
  unfold ev
  rw [qc_qm, TorusComb.qcc]

end EndMove

#print axioms EndMove.am2
#print axioms EndMove.diag
#print axioms EndMove.cube
#print axioms EndMove.back
