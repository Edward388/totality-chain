/-
  ym/VTailIb — T45, W-pos, pair route, region I-b assembly: for a ≥ 31, 7 ≤ 10·w (w = Z^(2a)), u = a·x with
  3 ≤ a·u and 50·u ≤ 9, t = xo·x ≥ 1/4, Z = 1 − x, 0 ≤ 100·x ≤ 1, the pair tail bracket 2·Alt_m + bd at m = 10a³ is
  nonnegative.  As region IIb (ym/VTailII) with
    u_le      10·U ≤ 7 from y ≤ 5/8 (YCover.y_le)
    box       the wedge of VRemCb: 10(1 − w) ≤ 3 and 8x ≤ (1 − w)² (3x ≤ u², 41u ≤ 25(1 − w))
    rd_le     1000·R_d ≤ (3600, 81000, 1980000)·s³, s = 1 − w   (VRemGeo.geo_d and VRemCs)
    xs, as1   50·x ≤ s and 1 ≤ a·s                      (from 41·a·x ≤ 25·s, a ≥ 31, 3 ≤ a²x)
    marg_Ib   s·(xo² + (a·xo + a)) + (P₀R₀ + (2aB·R₁ + B·R₂)) ≤ gP   (VHeadIw.head_Iw)
    tail_Ib   0 ≤ 2·Alt_m + bd                          (VTailPos.tail_pos with the far head VFarIs.far_s)
  Lean 4 core only, no axioms.
-/
import ym.VFarIs
import ym.VHeadIw
import ym.VRemCs
import ym.VRemII
import ym.VRemCb
import ym.VTailPos
import ym.VTailII
import ym.YCover
import ym.WCover
import ym.RingZ

namespace VTailIb

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem u_split (Z : R) (a xo : Nat) : pwR K Z (2 * (a + xo) + 1) = K.mul (pwR K Z (2 * a)) (pwR K Z (2 * xo + 1)) := by
  have n : 2 * (a + xo) + 1 = 2 * a + (2 * xo + 1) := by lib_nat
  rw [n, GKS.pwR_add K Z (2 * a) (2 * xo + 1)]

theorem bq_eq (w y Z : R) : VHeadIw.Bq K w y Z = VPairTheta2.cB K (K.mul w y) (K.mul (K.mul (K.mul w y) (K.mul w y)) (K.mul Z Z)) := rfl

set_option maxHeartbeats 0 in
theorem pq_eq (w y Z : R) (a xo : Nat) : VHeadIw.Pq K w y Z (cN K a) (cN K xo) = VRemII.P0 K (K.mul w y) Z a xo := by
  unfold VHeadIw.Pq VHeadIw.Bq VRemII.P0 VRemP.mid VRemP.lst VPairTheta2.cB
  rw [SU2Char.cN_add K a xo]
  generalize cN K a = A
  generalize cN K xo = X
  unfold SU2Char.cN
  ring_z

/-- the remainder bound of region II -/
def rr (x : R) (a xo m : Nat) : R :=
  K.add (K.mul (VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo) (VRemI.R0 K x a m))
    (K.add (K.mul (K.mul (K.mul (cN K 2) (cN K a)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))
        (K.mul (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))))))
        (VRemI.R1 K x a m))
      (K.mul (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))
        (K.mul (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))))
        (VRemI.R2 K x a m)))

/-- the region -/
structure Reg (x : R) (a xo : Nat) : Prop where
  a31 : 31 ≤ a
  w7 : O.le (cN K 7) (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a)))
  hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))
  hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9)
  ht : O.le K.one (K.mul (cN K 4) (K.mul (cN K xo) x))
  x0 : O.le K.zero x
  x1 : O.le (K.mul (cN K 100) x) K.one
  xx : O.le x K.one

/-- y ≤ 5/8 -/
theorem y5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    O.le (K.mul (cN K 8) (pwR K (K.add K.one (K.neg x)) (2 * xo + 1))) (cN K 5) :=
  YCover.y_le K O h1 h10 x H.x0 H.xx H.x1 xo H.ht

theorem u_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    O.le K.zero (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) ∧ O.le (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) K.one ∧
    O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (cN K 7) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have y0 := AreaLower.pw_nn K O _ z0 h1 (2 * xo + 1)
  have y8 := y5 K O h1 h10 x a xo H
  refine ⟨AreaLower.pw_nn K O _ z0 h1 _, HeatClass.pw_le_one K O _ z0 z1 _, ?_⟩
  rw [VTailII.u_split K _ a xo]
  have m := O.mul_le_mul_right _ _ _ w1 y0
  generalize pwR K (K.add K.one (K.neg x)) (2 * a) = w at m ⊢
  generalize pwR K (K.add K.one (K.neg x)) (2 * xo + 1) = y at m y0 y8 ⊢
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 8) _ (B2Box.pos_succ K O h1 h10 7)
  have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) (VHPart.le_sub K O _ _ y8)) (B2Box.cN_nn K O h1 6))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) (VHPart.le_sub K O _ _ m))
  refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **the Boole-8 remainder on region I-b** with the exact coefficient bounds -/
theorem rem_Ib (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (H : Reg K O x a xo) :
    VRemP.Ab K O (rr K x a xo m) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K (K.add K.one (K.neg x)) (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) 8) m) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have U := u_le K O h1 h10 x a xo H
  have hB := VRemII.b_nn K O h1 h10 _ x U.1 U.2.1 U.2.2 H.x0 H.x1
  have hM : O.le K.one (cN K (a + xo)) := by
    rw [← VRemI.c1]
    exact SU2CharExp.cN_mono K O h1 1 (a + xo) (Nat.le_trans (Nat.le_trans (by decide) H.a31) (Nat.le_add_right a xo))
  have hk := VRemII.k_nn K O h1 h10 _ _ _ U.1 U.2.2 z0 z1 hM
  have p0 := VRemII.p0_sgn K O h1 _ _ a xo hB hk
  have q0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 a)) hB
  have p1 := VRemP.ab_neg K O _ _ (VRemP.ab_nn K O _ _ q0 (O.le_refl _))
  have p2 := VRemP.ab_neg K O _ _ (VRemP.ab_nn K O _ _ hB (O.le_refl _))
  rw [VRemI.v_eq K (K.add K.one (K.neg x)) (a + xo)]
  exact VPairRem.rem_P K O h1 h10 _ _ _ _ _ _ _ _ _ _ _ m p0 p1 p2
    (R2a7Rem0.rem0 K O h1 h10 _ x w0 w1 H.x0 H.x1 m) (R2a7Rem.rem1 K O h1 h10 _ x w0 w1 H.x0 H.x1 m)
    (R2a7Rem.rem2 K O h1 h10 _ x w0 w1 H.x0 H.x1 m)

/-- 0 < u from 3 ≤ a·u -/
theorem pos_u (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    Pos K O (K.mul (cN K a) x) := by
  refine ⟨O.mul_nonneg _ _ (B2Box.cN_nn K O h1 a) H.x0, fun e => ?_⟩
  have h := H.hv
  rw [e] at h
  have z : K.mul (cN K a) K.zero = K.zero := by
    generalize cN K a = c
    lib_ring
  rw [z] at h
  exact (B2Box.pos_succ K O h1 h10 2).2 (O.le_antisymm _ _ h (B2Box.cN_nn K O h1 3))

set_option maxHeartbeats 0 in
/-- the wedge of VRemCb for y = 1 − w -/
theorem box (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    VRemCb.Box K O (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) x := by
  have yl := VRemI.y_lo K O h1 h10 x H.x0 H.xx a H.hu
  have up := pos_u K O h1 h10 x a xo H
  have yp := VRemI.pos_y K O h1 h10 _ _ up yl
  have ux := VRemI.ux K O x H.x0 a H.hv
  have v7 := VHPart.le_sub K O _ _ H.w7
  generalize pwR K (K.add K.one (K.neg x)) (2 * a) = w at yl yp v7 ⊢
  have y3 : O.le (K.mul (cN K 10) (K.add K.one (K.neg w))) (cN K 3) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ v7 (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  generalize K.add K.one (K.neg w) = y at yl yp y3 ⊢
  generalize K.mul (cN K a) x = u at ux yl up
  refine ⟨yp, yp.1, y3, H.x0, ?_⟩
  have u41 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 41) up.1
  have s := WCover.sq_le K O _ _ u41 yl
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 625) _ (B2Box.pos_succ K O h1 h10 624)
  have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ s)
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 1681) (VHPart.le_sub K O _ _ ux))) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 43) H.x0)
  refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

/-- **1000·R_d ≤ C_d** on region I-b -/
theorem rd_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (H : Reg K O x a xo) :
    O.le (K.mul (cN K 1000) (VRemI.R0 K x a m)) (K.mul (cN K 3600) (LibRing.pw K (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) 3)) ∧
    O.le (K.mul (cN K 1000) (VRemI.R1 K x a m)) (K.mul (cN K 81000) (LibRing.pw K (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) 3)) ∧
    O.le (K.mul (cN K 1000) (VRemI.R2 K x a m)) (K.mul (cN K 1980000) (LibRing.pw K (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) 3)) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have B := box K O h1 h10 x a xo H
  have g0 := VRemGeo.geo0 K O h1 _ x w0 w1 H.x0 H.xx m
  have g1 := VRemGeo.geo1 K O h1 _ x w0 w1 H.x0 H.xx m
  have g2 := VRemGeo.geo2 K O h1 _ x w0 w1 H.x0 H.xx m
  rw [N0BandM.pwR_pw K _ 9] at g0
  rw [N0BandM.pwR_pw K _ 10] at g1
  rw [N0BandM.pwR_pw K _ 11] at g2
  exact ⟨VRemCs.R0_le K O h1 h10 _ x _ B g0, VRemCs.R1_le K O h1 h10 _ x _ B g1, VRemCs.R2_le K O h1 h10 _ x _ B g2⟩

/-- the room left for the far head: s·(xo² + (a·xo + a)), s = 1 − w -/
def qq (x : R) (a xo : Nat) : R :=
  K.mul (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))

/-- the remainder sum with s^3-weighted bounds -/
theorem rem_w (S p q s r0 r1 r2 : R) (C0 C1 C2 : Nat) (hp : O.le K.zero p) (hq : O.le K.zero q) (hs : O.le K.zero s)
    (a0 : O.le (K.mul (cN K 1000) r0) (K.mul (cN K C0) S)) (a1 : O.le (K.mul (cN K 1000) r1) (K.mul (cN K C1) S))
    (a2 : O.le (K.mul (cN K 1000) r2) (K.mul (cN K C2) S)) :
    O.le (K.mul (cN K 1000) (K.add (K.mul p r0) (K.add (K.mul q r1) (K.mul s r2))))
      (K.mul S (K.add (K.mul (cN K C0) p) (K.add (K.mul (cN K C1) q) (K.mul (cN K C2) s)))) := by
  have t := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ p a0 hp)
    (O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ q a1 hq) (O.mul_le_mul_right _ _ s a2 hs))
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_))
  · generalize cN K 1000 = n
    lib_ring
  · generalize cN K C0 = c0
    generalize cN K C1 = c1
    generalize cN K C2 = c2
    lib_ring

/-- 50·x ≤ s from 41·a·x ≤ 25·s and a ≥ 31 -/
theorem xs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    O.le (K.mul (cN K 50) x) (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) := by
  have yl := VRemI.y_lo K O h1 h10 x H.x0 H.xx a H.hu
  have m := O.mul_le_mul_right _ _ x (SU2CharExp.cN_mono K O h1 31 a H.a31) H.x0
  have m41 := PolyMono.mul_le_left K O (cN K 41) _ _ (B2Box.cN_nn K O h1 41) m
  generalize K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a))) = s at yl ⊢
  have p25 : Pos K O (cN K 25) := B2Box.pos_succ K O h1 h10 24
  apply O.pos_cancel _ _ _ p25.1 p25.2
  have d : O.le (K.mul (cN K 1250) x) (K.mul (cN K 41) (K.mul (cN K 31) x)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 21) H.x0) (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ d (O.le_trans _ _ _ m41
    (O.le_trans _ _ _ yl (R2aAbs.leq K O _ _ ?_))))
  · unfold SU2Char.cN
    ring_z
  · generalize cN K 25 = c
    lib_ring

/-- 1 ≤ a·s from 41·a·x ≤ 25·s and 3 ≤ a·(a·x) -/
theorem as1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo) :
    O.le K.one (K.mul (cN K a) (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a))))) := by
  have yl := VRemI.y_lo K O h1 h10 x H.x0 H.xx a H.hu
  have ma := PolyMono.mul_le_left K O (cN K a) _ _ (B2Box.cN_nn K O h1 a) yl
  have m41 := PolyMono.mul_le_left K O (cN K 41) _ _ (B2Box.cN_nn K O h1 41) H.hv
  generalize K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a))) = s at ma ⊢
  have p25 : Pos K O (cN K 25) := B2Box.pos_succ K O h1 h10 24
  apply O.pos_cancel _ _ _ p25.1 p25.2
  have d : O.le (K.mul K.one (cN K 25)) (K.mul (cN K 41) (cN K 3)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (B2Box.cN_nn K O h1 98) (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  refine O.le_trans _ _ _ d (O.le_trans _ _ _ m41 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_)
    (O.le_trans _ _ _ ma (R2aAbs.leq K O _ _ ?_))))
  · generalize cN K a = A
    generalize cN K 41 = c
    generalize K.mul A x = u
    lib_ring
  · generalize cN K a = A
    generalize cN K 25 = c
    lib_ring

set_option maxHeartbeats 0 in
/-- **the margin on region I-b**: far-head room plus the remainder bound is at most gP -/
theorem marg_Ib (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (H : Reg K O x a xo) :
    O.le (K.add (qq K x a xo) (rr K x a xo m)) (VH8Poly.gP K (K.add K.one (K.neg x)) a xo) := by
  have Bx := box K O h1 h10 x a xo H
  have hh := VHeadIw.head_Iw K O h1 h10 x a xo H.a31 Bx.yp Bx.y3 (y5 K O h1 h10 x a xo H) H.x0 (xs K O h1 h10 x a xo H) H.xx
  rw [show LibRing.sub K K.one x = K.add K.one (K.neg x) from rfl] at hh
  unfold VHeadIw.rm at hh
  rw [pq_eq, bq_eq, ← u_split K _ a xo] at hh
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have U := u_le K O h1 h10 x a xo H
  have hB := VRemII.b_nn K O h1 h10 _ x U.1 U.2.1 U.2.2 H.x0 H.x1
  have hM : O.le K.one (cN K (a + xo)) := by
    rw [← VRemI.c1]
    exact SU2CharExp.cN_mono K O h1 1 (a + xo) (Nat.le_trans (Nat.le_trans (by decide) H.a31) (Nat.le_add_right a xo))
  have hk := VRemII.k_nn K O h1 h10 _ _ _ U.1 U.2.2 z0 z1 hM
  have P0n : O.le K.zero (VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo) :=
    by
      have p := VRemII.p0_sgn K O h1 _ _ a xo hB hk
      have s := O.le_trans _ _ _ p.1 p.2
      have t := VHPart.le_sub K O _ _ s
      have e : K.add (VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo)
          (K.neg (K.neg (VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo))) =
          K.mul (cN K 2) (VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo) := by
        rw [VRemI.c2]
        generalize VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo = p
        lib_ring
      rw [e] at t
      exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 1) t
  have q0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 a)) hB
  have R := rd_le K O h1 h10 x a xo m H
  have rc := rem_w K O _ _ _ _ _ _ _ 3600 81000 1980000 P0n q0 hB R.1 R.2.1 R.2.2
  -- 1000·(qq + rr) ≤ rm ≤ 1000·gP
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 1000) (qq K x a xo))) rc
  unfold qq at s
  unfold rr qq
  have p1000 : Pos K O (cN K 1000) := B2Box.pos_succ K O h1 h10 999
  apply O.pos_cancel _ _ (cN K 1000) p1000.1 p1000.2
  have t := O.le_trans _ _ _ s hh
  generalize VH8Poly.gP K (K.add K.one (K.neg x)) a xo = g at t ⊢
  generalize VRemII.P0 K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) a xo = P at t ⊢
  generalize VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))
    (K.mul (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))) = B at t ⊢
  generalize VRemI.R0 K x a m = r0 at t ⊢
  generalize VRemI.R1 K x a m = r1 at t ⊢
  generalize VRemI.R2 K x a m = r2 at t ⊢
  generalize cN K a = A at t ⊢
  generalize cN K xo = X at t ⊢
  generalize K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a))) = sw at t ⊢
  have e1 : K.mul (K.add (K.mul sw (K.add (K.mul X X) (K.add (K.mul A X) A))) (K.add (K.mul P r0) (K.add (K.mul (K.mul (K.mul (cN K 2) A) B) r1) (K.mul B r2)))) (cN K 1000) =
      K.add (K.mul (cN K 1000) (K.mul sw (K.add (K.mul X X) (K.add (K.mul A X) A)))) (K.mul (cN K 1000) (K.add (K.mul P r0) (K.add (K.mul (K.mul (K.mul (cN K 2) A) B) r1) (K.mul B r2)))) := by
    generalize cN K 1000 = c
    generalize cN K 2 = d
    lib_ring
  have e3 : K.mul g (cN K 1000) = K.mul (cN K 1000) g := K.mul_comm _ _
  rw [e1, e3]
  exact t

/-- 0 ≤ x, 100·x ≤ 1 ⇒ x + x ≤ 1 -/
theorem x2 (h1 : O.le K.zero K.one) (x : R) (x0 : O.le K.zero x) (x1 : O.le (K.mul (cN K 100) x) K.one) : O.le (K.add x x) K.one := by
  apply VThetaLo.le_of_sub_nn K O
  have e : K.add K.one (K.neg (K.add x x)) = K.add (K.add K.one (K.neg (K.mul (cN K 100) x))) (K.mul (cN K 98) x) := by
    unfold SU2Char.cN
    ring_z
  rw [e]
  exact HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ x1) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 98) x0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **the pair tail bracket is nonnegative on region I-b** -/
theorem tail_Ib (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a xo)
    (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero
      (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K (K.add K.one (K.neg x)) (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (a + k)) (VFarI.mF a)))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K (K.add K.one (K.neg x)) (a + xo) a))
        (K.mul (K.add (K.add (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)))
          (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) a))))
        (K.mul (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) (a + 1))))) :=
  VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a) (qq K x a xo) (rr K x a xo (VFarI.mF a))
    (marg_Ib K O h1 h10 x a xo (VFarI.mF a) H)
    (VFarIs.far_s K O h1 h10 x _ H.x0 H.xx (x2 K O h1 x H.x0 H.x1) a xo (Nat.le_trans (by decide) H.a31) H.hv (as1 K O h1 h10 x a xo H))
    (rem_Ib K O h1 h10 x a xo (VFarI.mF a) H)

end VTailIb

#print axioms VTailIb.u_split
#print axioms VTailIb.bq_eq
#print axioms VTailIb.pq_eq
#print axioms VTailIb.y5
#print axioms VTailIb.u_le
#print axioms VTailIb.pos_u
#print axioms VTailIb.rem_Ib
#print axioms VTailIb.box
#print axioms VTailIb.rd_le
#print axioms VTailIb.rem_w
#print axioms VTailIb.xs
#print axioms VTailIb.as1
#print axioms VTailIb.marg_Ib
#print axioms VTailIb.x2
#print axioms VTailIb.tail_Ib
