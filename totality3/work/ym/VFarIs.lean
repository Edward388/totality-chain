/-
  ym/VFarIs — T45, W-pos, pair route, region I-b: the far head of ym/VFarIb with the factor s (s = 1 − w on
  region I-b, where 1 ≤ a·s from 41·a·x ≤ 25·s and 3 ≤ a²x), so that it fits in the room s·(xo² + (a·xo + a)) left by
  a head certificate that vanishes with s:
    cst2     16384·(10A³ + 7)²·A ≤ (6A²)^10 for A ≥ 1
    dec_s    1 ≤ a·s, 3 ≤ a·(a·x)  ⇒  16384·E²·w^(10a³) ≤ s
    far_s    |hsum(G; 10a³)| ≤ s·(xo² + (a·xo + a))
  Lean 4 core only, no axioms.
-/
import ym.VFarIb

namespace VFarIs

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 16384·(10A³ + 7)²·A ≤ (6A²)^10 for A = 1 + D, D ≥ 0 -/
theorem cst2 (h1 : O.le K.zero K.one) (D : R) (hD : O.le K.zero D) :
    O.le (K.mul (K.mul (cN K 16384) (K.mul (K.add (K.mul (K.mul (K.mul (K.add D K.one) (K.add D K.one)) (K.add D K.one)) (cN K 10)) (cN K 7))
        (K.add (K.mul (K.mul (K.mul (K.add D K.one) (K.add D K.one)) (K.add D K.one)) (cN K 10)) (cN K 7)))) (K.add D K.one))
      (pwR K (K.mul (cN K 6) (K.mul (K.add D K.one) (K.add D K.one))) 10) := by
  have hA : O.le K.one (K.add D K.one) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ hD (R2aAbs.leq K O _ _ ?_)
    generalize D = d
    lib_ring
  rw [N0BandM.pwR_pw K _ 10]
  generalize K.add D K.one = A at hA ⊢
  have a0 : O.le K.zero A := O.le_trans _ _ _ h1 hA
  have p3 := VFarHead.one_le_pwR K O h1 A hA 3
  have p13 := VFarHead.one_le_pwR K O h1 A hA 13
  rw [N0BandM.pwR_pw K _ 3] at p3
  rw [N0BandM.pwR_pw K _ 13] at p13
  have q1 := VHPart.le_sub K O _ _ p3
  have q13 := VHPart.le_sub K O _ _ p13
  apply VThetaLo.le_of_sub_nn K O
  have s := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 114688) (O.mul_nonneg _ _ a0 (O.mul_nonneg _ _ q1
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 27) (PolyBox.pw_nn K O h1 A a0 3)) (B2Box.cN_nn K O h1 7)))))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4734976) (O.mul_nonneg _ _ (PolyBox.pw_nn K O h1 A a0 7) q13)))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 55731200) (PolyBox.pw_nn K O h1 A a0 20))
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

/-- **16384·E²·w^(10a³) ≤ s once 1 ≤ a·s and 3 ≤ a·(a·x)** -/
theorem dec_s (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x s : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (has : O.le K.one (K.mul (cN K a) s)) :
    O.le (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))
      (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a)))) s := by
  have dw := VFarHead.dec_w K O h1 x hx hx1 a 10 hv
  have em : VFarI.mF a = a * a * a * 10 := rfl
  have z0 := VRemI.z_nn K O x hx1
  have W0 := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O _ z0 h1 (2 * a)) h1 (VFarI.mF a)
  rw [← em] at dw
  generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a) = W at dw W0 ⊢
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 0)
  | succ b =>
    rw [VFarIb.eE K b]
    rw [SU2Char.cN_add K b 1, VRemI.c1 K] at dw has
    have c := cst2 K O h1 (cN K b) (B2Box.cN_nn K O h1 b)
    have m := O.mul_le_mul_right _ _ W c W0
    have pA : Pos K O (K.add (cN K b) K.one) := by
      have p := B2Box.pos_succ K O h1 h10 b
      rw [SU2Char.cN_add K b 1, VRemI.c1 K] at p
      exact p
    apply O.pos_cancel _ _ _ pA.1 pA.2
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_)
      (O.le_trans _ _ _ dw (O.le_trans _ _ _ has (R2aAbs.leq K O _ _ ?_)))))
    · generalize K.add (K.mul (K.mul (K.mul (K.add (cN K b) K.one) (K.add (cN K b) K.one)) (K.add (cN K b) K.one)) (cN K 10)) (cN K 7) = E
      generalize K.add (cN K b) K.one = A
      generalize cN K 16384 = c
      lib_ring
    · generalize pwR K (K.mul (cN K 6) (K.mul (K.add (cN K b) K.one) (K.add (cN K b) K.one))) 10 = P
      lib_ring
    · generalize K.add (cN K b) K.one = A
      lib_ring

theorem far_s (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x s : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx2 : O.le (K.add x x) K.one) (a xo : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (has : O.le K.one (K.mul (cN K a) s)) :
    VRemP.Ab K O (K.mul s (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a)) := by
  refine VFarHead.ab_mono K O _ _ _ (VFarII.far_abs1 K O h1 h10 x hx hx1 a xo) ?_
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (VFarI.mF a)
  have c := VFarII.cF1_le K O h1 x a xo ha hx2
  have d := dec_s K O h1 h10 x s hx hx1 a ha hv has
  have s1 := PolyMono.mul_le_left K O (cN K 1024) _ _ (B2Box.cN_nn K O h1 1024) (O.mul_le_mul_right _ _ _ c W0)
  unfold VFarII.hB1
  refine O.le_trans _ _ _ s1 ?_
  have Q0 : O.le K.zero (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) := by
    have nx := B2Box.cN_nn K O h1 xo
    have na := B2Box.cN_nn K O h1 a
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nx nx) (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ na nx) na)
  have s2 := PolyMono.mul_le_left K O _ _ _ Q0 d
  have e : K.mul (cN K 1024) (K.mul (K.mul (cN K 16) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))
        (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))))) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a))) =
      K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))
        (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a)))) := by
    generalize cN K (VFarI.mF a + 7) = E
    generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a) = W
    generalize cN K a = A
    generalize cN K xo = X
    unfold SU2Char.cN
    ring_z
  have e1 : K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) s =
      K.mul s (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) := by
    generalize K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) = q
    lib_ring
  rw [e1] at s2
  rw [e]
  exact s2

end VFarIs

#print axioms VFarIs.cst2
#print axioms VFarIs.dec_s
#print axioms VFarIs.far_s
