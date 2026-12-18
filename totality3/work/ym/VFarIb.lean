/-
  ym/VFarIb — T45, W-pos, pair route, region I-b (t = xo·x ≥ 1/4, t unbounded): the far head of the pair tail at
  m = 10·a³ fits in the room xo² + (a·xo + a), as on region II (ym/VFarII) but with the decay of region I:
    cst      16384·(10a³ + 7)² ≤ (6a²)^10 for a ≥ 1            (10a³ + 7 ≤ 17a³ and 16384·289 ≤ 6^10)
    dec_Ib   3 ≤ a·(a·x)  ⇒  16384·E²·w^(10a³) ≤ 1            (VFarHead.dec_w: w^(10a³)·(6a²)^10 ≤ 1)
    far_Ib   |hsum(G; 10a³)| ≤ xo² + (a·xo + a)               (VFarII.far_abs1, VFarII.cF1_le with d = 1 data)
  Lean 4 core only, no axioms.
-/
import ym.VFarII
import ym.VHPart
import ym.R2aAbs

namespace VFarIb

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 16384·(10A³ + 7)² ≤ (6A²)^10 for A = 1 + D, D ≥ 0 -/
theorem cst (h1 : O.le K.zero K.one) (D : R) (hD : O.le K.zero D) :
    O.le (K.mul (cN K 16384) (K.mul (K.add (K.mul (K.mul (K.mul (K.add D K.one) (K.add D K.one)) (K.add D K.one)) (cN K 10)) (cN K 7))
        (K.add (K.mul (K.mul (K.mul (K.add D K.one) (K.add D K.one)) (K.add D K.one)) (cN K 10)) (cN K 7))))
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
  have p14 := VFarHead.one_le_pwR K O h1 A hA 14
  rw [N0BandM.pwR_pw K _ 3] at p3
  rw [N0BandM.pwR_pw K _ 14] at p14
  have q1 := VHPart.le_sub K O _ _ p3
  have q14 := VHPart.le_sub K O _ _ p14
  apply VThetaLo.le_of_sub_nn K O
  have s := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 114688) (O.mul_nonneg _ _ q1
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 27) (PolyBox.pw_nn K O h1 A a0 3)) (B2Box.cN_nn K O h1 7))))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4734976) (O.mul_nonneg _ _ (PolyBox.pw_nn K O h1 A a0 6) q14)))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 55731200) (PolyBox.pw_nn K O h1 A a0 20))
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

/-- the coefficient E = 10a³ + 7 -/
theorem eE (b : Nat) : cN K (VFarI.mF (b + 1) + 7) =
    K.add (K.mul (K.mul (K.mul (K.add (cN K b) K.one) (K.add (cN K b) K.one)) (K.add (cN K b) K.one)) (cN K 10)) (cN K 7) := by
  unfold VFarI.mF
  rw [SU2Char.cN_add K ((b + 1) * (b + 1) * (b + 1) * 10) 7, SU2CharExp.cN_mul K ((b + 1) * (b + 1) * (b + 1)) 10,
    SU2CharExp.cN_mul K ((b + 1) * (b + 1)) (b + 1), SU2CharExp.cN_mul K (b + 1) (b + 1), SU2Char.cN_add K b 1, VRemI.c1 K]

/-- **16384·E²·w^(10a³) ≤ 1 on 3 ≤ a·(a·x)** -/
theorem dec_Ib (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) :
    O.le (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))
      (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a)))) K.one := by
  have dw := VFarHead.dec_w K O h1 x hx hx1 a 10 hv
  have em : VFarI.mF a = a * a * a * 10 := rfl
  have z0 := VRemI.z_nn K O x hx1
  have W0 := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O _ z0 h1 (2 * a)) h1 (VFarI.mF a)
  rw [← em] at dw
  generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a) = W at dw W0 ⊢
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 0)
  | succ b =>
    rw [eE K b]
    rw [SU2Char.cN_add K b 1, VRemI.c1 K] at dw
    have c := cst K O h1 (cN K b) (B2Box.cN_nn K O h1 b)
    have m := O.mul_le_mul_right _ _ W c W0
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) dw))
    · generalize K.add (K.mul (K.mul (K.mul (K.add (cN K b) K.one) (K.add (cN K b) K.one)) (K.add (cN K b) K.one)) (cN K 10)) (cN K 7) = E
      generalize cN K 16384 = c
      lib_ring
    · generalize pwR K (K.mul (cN K 6) (K.mul (K.add (cN K b) K.one) (K.add (cN K b) K.one))) 10 = P
      lib_ring

theorem far_Ib (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx2 : O.le (K.add x x) K.one) (a xo : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) :
    VRemP.Ab K O (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a)) := by
  refine VFarHead.ab_mono K O _ _ _ (VFarII.far_abs1 K O h1 h10 x hx hx1 a xo) ?_
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (VFarI.mF a)
  have c := VFarII.cF1_le K O h1 x a xo ha hx2
  have d := dec_Ib K O h1 x hx hx1 a ha hv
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
  have e1 : K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) K.one =
      K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) := by
    generalize K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) = q
    lib_ring
  rw [e1] at s2
  rw [e]
  exact s2

end VFarIb

#print axioms VFarIb.cst
#print axioms VFarIb.eE
#print axioms VFarIb.dec_Ib
#print axioms VFarIb.far_Ib
