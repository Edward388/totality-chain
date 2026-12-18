/-
  ym/VTailC — T45, W-pos, pair route, step e9c: the pair tail bracket is nonnegative on region I, given the margin form
  of the head polynomial.  With S = 256·a⁴x³ + 512·a⁴·xo·x³ (VL3MargI) and m = 10·a³ (VFarI.mF):
    marg_cancel   T·(h0·a⁸x³a⁷⁸ + h1·a⁴·xo·x³a⁸²) ≤ C·(a⁸²·g), T·h0 = 256·C, T·h1 = 512·C  ⇒  S ≤ g
    err_le        hB + rB ≤ S       (VFarI.far_I: x²·hB ≤ 4u⁴x;  VRemI.rem_I: x²·rB ≤ 248u⁴x + 496u⁴t)
    tail_of_marg  S ≤ gP  ⇒  0 ≤ 2·Alt_m + bd     for 100x ≤ 1, 50ax ≤ 9, 4·xo·x ≤ 1, 3 ≤ a·(a·x)
  Lean 4 core only, no axioms.
-/
import ym.VFarI
import ym.VTailPos

namespace VTailC

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the margin -/
def S (A X x : R) : R :=
  K.add (K.mul (cN K 256) (K.mul (LibRing.pw K A 4) (LibRing.pw K x 3)))
    (K.mul (cN K 512) (K.mul (K.mul (LibRing.pw K A 4) X) (LibRing.pw K x 3)))

theorem marg_eq (c0 c1 A X x : R) :
    K.add (K.mul c0 (K.mul (K.mul (LibRing.pw K A 8) (LibRing.pw K x 3)) (LibRing.pw K A 78)))
      (K.mul c1 (K.mul (K.mul (K.mul (LibRing.pw K A 4) (LibRing.pw K X 1)) (LibRing.pw K x 3)) (LibRing.pw K A 82))) =
    K.mul (LibRing.pw K A 82) (K.add (K.mul c0 (K.mul (LibRing.pw K A 4) (LibRing.pw K x 3)))
      (K.mul c1 (K.mul (K.mul (LibRing.pw K A 4) X) (LibRing.pw K x 3)))) := by
  have e1 : LibRing.pw K A 82 = K.mul (LibRing.pw K A 4) (LibRing.pw K A 78) := VRemMaj.pw_add K A 4 78
  have e2 : LibRing.pw K A 8 = K.mul (LibRing.pw K A 4) (LibRing.pw K A 4) := VRemMaj.pw_add K A 4 4
  have e3 : LibRing.pw K X 1 = X := K.one_mul X
  rw [e1, e2, e3]
  generalize LibRing.pw K A 78 = p
  generalize LibRing.pw K A 4 = q
  generalize LibRing.pw K x 3 = y
  lib_ring

theorem marg_cancel (h1 : O.le K.zero K.one) (T H0 H1 C : Nat) (e0 : T * H0 = C * 256) (e1 : T * H1 = C * 512)
    (hC : Pos K O (cN K C)) (A X x g : R) (hA : Pos K O (LibRing.pw K A 82))
    (h : O.le (K.mul (cN K T) (K.add (K.mul (cN K H0) (K.mul (K.mul (LibRing.pw K A 8) (LibRing.pw K x 3)) (LibRing.pw K A 78)))
        (K.mul (cN K H1) (K.mul (K.mul (K.mul (LibRing.pw K A 4) (LibRing.pw K X 1)) (LibRing.pw K x 3)) (LibRing.pw K A 82)))))
      (K.mul (cN K C) (K.mul (LibRing.pw K A 82) g))) : O.le (S K A X x) g := by
  rw [marg_eq] at h
  have P := B2Box.pos_mul K O _ _ hC hA
  apply O.pos_cancel _ _ _ P.1 P.2
  have f0 : K.mul (cN K T) (cN K H0) = K.mul (cN K C) (cN K 256) := by
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, e0]
  have f1 : K.mul (cN K T) (cN K H1) = K.mul (cN K C) (cN K 512) := by
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, e1]
  unfold S
  generalize K.mul (LibRing.pw K A 4) (LibRing.pw K x 3) = p at h ⊢
  generalize K.mul (K.mul (LibRing.pw K A 4) X) (LibRing.pw K x 3) = q at h ⊢
  generalize LibRing.pw K A 82 = v at h ⊢
  have s1 : K.mul (cN K T) (K.mul v (K.add (K.mul (cN K H0) p) (K.mul (cN K H1) q))) =
      K.mul v (K.add (K.mul (K.mul (cN K T) (cN K H0)) p) (K.mul (K.mul (cN K T) (cN K H1)) q)) := by
    generalize cN K T = t
    generalize cN K H0 = a
    generalize cN K H1 = b
    lib_ring
  rw [s1, f0, f1] at h
  generalize cN K C = c at h ⊢
  generalize cN K 256 = a at h ⊢
  generalize cN K 512 = b at h ⊢
  have s2 : K.mul v (K.add (K.mul (K.mul c a) p) (K.mul (K.mul c b) q)) =
      K.mul (K.add (K.mul a p) (K.mul b q)) (K.mul c v) := by lib_ring
  have s3 : K.mul c (K.mul v g) = K.mul g (K.mul c v) := by lib_ring
  rw [s2, s3] at h
  exact h

/-- 3 ≤ A·(A·x) forces A ≠ 0 and x ≠ 0 -/
theorem pos_of_v (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A x : R) (hA : O.le K.zero A) (hx : O.le K.zero x)
    (hv : O.le (cN K 3) (K.mul A (K.mul A x))) : Pos K O A ∧ Pos K O x := by
  have p := B2Box.pos_succ K O h1 h10 2
  refine ⟨⟨hA, fun e => p.2 ?_⟩, ⟨hx, fun e => p.2 ?_⟩⟩
  · rw [e] at hv
    have z : K.mul K.zero (K.mul K.zero x) = K.zero := by lib_ring
    rw [z] at hv
    exact O.le_antisymm _ _ hv p.1
  · rw [e] at hv
    have z : K.mul A (K.mul A K.zero) = K.zero := by lib_ring
    rw [z] at hv
    exact O.le_antisymm _ _ hv p.1

/-- n ≥ 1 and n·y ≤ 1 ⇒ y ≤ 1 -/
theorem le_one_of (h1 : O.le K.zero K.one) (n : Nat) (y : R) (hy : O.le K.zero y) (h : O.le (K.mul (cN K (n + 1)) y) K.one) :
    O.le y K.one := by
  refine O.le_trans _ _ _ ?_ h
  have t := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 n) hy) (O.le_refl y)
  rw [K.zero_add] at t
  have e : K.add (K.mul (cN K n) y) y = K.mul (cN K (n + 1)) y := by
    rw [SU2Char.cN_add, VRemI.c1]
    generalize cN K n = c
    lib_ring
  rw [e] at t
  exact t

/-- **far head plus Boole remainder stay below the margin** -/
theorem err_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 1 ≤ a) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9))
    (ht : O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one) :
    O.le (K.add (VFarI.hB K x a xo) (VRemI.rB K x a xo (VFarI.mF a))) (S K (cN K a) (cN K xo) x) := by
  have ca := B2Box.cN_nn K O h1 a
  have cx := B2Box.cN_nn K O h1 xo
  have P := pos_of_v K O h1 h10 _ _ ca hx hv
  have u0 := O.mul_nonneg _ _ ca hx
  have hu1 : O.le (K.mul (cN K a) x) K.one := by
    apply VThetaLo.le_of_sub_nn K O
    refine B2Box.nn_cancel K O (cN K 50) _ (B2Box.pos_succ K O h1 h10 49) ?_
    have t := VHPart.le_sub K O _ _ (O.le_trans _ _ _ hu (SU2CharExp.cN_mono K O h1 9 50 (by decide)))
    generalize K.mul (cN K a) x = u at t ⊢
    generalize cN K 50 = c at t ⊢
    have e : K.add c (K.neg (K.mul c u)) = K.mul c (K.add K.one (K.neg u)) := by lib_ring
    rw [e] at t
    exact t
  have f := VFarI.far_I K O h1 h10 x a xo ha hx hx1 hu1 (le_one_of K O h1 3 _ (O.mul_nonneg _ _ cx hx) ht) hv
  have r := VRemI.rem_I K O h1 h10 x a xo (VFarI.mF a) hx hx1 (B2Box.pos_mul K O _ _ P.1 P.2) hv hu ht
  have s := O.add_le_add _ _ _ _ f r
  rw [N0BandM.pwR_pw K _ 4] at s
  have X := B2Box.pos_mul K O _ _ P.2 P.2
  apply O.pos_cancel _ _ _ X.1 X.2
  have c256 : cN K 256 = K.add (cN K 8) (cN K 248) := SU2Char.cN_add K 8 248
  have c512 : cN K 512 = K.add (cN K 16) (cN K 496) := SU2Char.cN_add K 16 496
  have c8 : cN K 8 = K.add (cN K 4) (cN K 4) := SU2Char.cN_add K 4 4
  have extra : O.le K.zero (K.add (K.mul (cN K 4) (K.mul (LibRing.pw K (K.mul (cN K a) x) 4) x))
      (K.mul (cN K 16) (K.mul (LibRing.pw K (K.mul (cN K a) x) 4) (K.mul (cN K xo) x)))) := by
    have p4 := PolyBox.pw_nn K O h1 _ u0 4
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ p4 hx))
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) (O.mul_nonneg _ _ p4 (O.mul_nonneg _ _ cx hx)))
  have q := O.add_le_add _ _ _ _ s extra
  have e1 : ∀ h r : R, K.add (K.add (K.mul (K.mul x x) h) (K.mul (K.mul x x) r)) K.zero = K.mul (K.add h r) (K.mul x x) := by
    intro h r
    lib_ring
  rw [e1] at q
  refine O.le_trans _ _ _ q (R2aAbs.leq K O _ _ ?_)
  unfold VRemQ.tR S
  rw [c256, c512, c8, PolyBox.pw_mul K (cN K a) x 4]
  have x4 : LibRing.pw K x 4 = K.mul (LibRing.pw K x 3) x := rfl
  rw [x4]
  generalize LibRing.pw K (cN K a) 4 = p
  generalize LibRing.pw K x 3 = y
  generalize cN K xo = X'
  generalize cN K 4 = n4
  generalize cN K 16 = n16
  generalize cN K 248 = n2
  generalize cN K 496 = n4'
  lib_ring

/-- **the pair tail bracket on region I from the margin** -/
theorem tail_of_marg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 1 ≤ a) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9))
    (ht : O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one)
    (hZ : Pos K O (K.add K.one (K.neg x)))
    (hS : O.le (S K (cN K a) (cN K xo) x) (VH8Poly.gP K (K.add K.one (K.neg x)) a xo)) :
    O.le K.zero
      (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K (K.add K.one (K.neg x)) (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (a + k)) (VFarI.mF a)))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K (K.add K.one (K.neg x)) (a + xo) a))
        (K.mul (K.add (K.add (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)))
          (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) a))))
        (K.mul (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) (a + 1))))) :=
  VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a) _ _
    (O.le_trans _ _ _ (err_le K O h1 h10 x a xo ha hx hx1 hx100 hv hu ht) hS)
    (VFarI.far_abs K O h1 h10 x hx hx1 a xo) (VRemI.rem_abs K O h1 h10 x hx hx1 hx100 a xo (VFarI.mF a))

end VTailC

#print axioms VTailC.marg_cancel
#print axioms VTailC.pos_of_v
#print axioms VTailC.err_le
#print axioms VTailC.tail_of_marg
