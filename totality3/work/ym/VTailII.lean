/-
  ym/VTailII — T45, W-pos, pair route, step e10, region IIb assembly: for a ≥ 31, 4 ≤ 10·w ≤ 7 (w = Z^(2a)),
  Z = 1 − x, 0 ≤ 100·x ≤ 1, the pair tail bracket 2·Alt_m + bd at m = 10a³ is nonnegative.
    pq_eq     the head polynomial's P₀ (VHeadIIb.Pq at U = w·y) is VRemII.P0, and Bq is B
    rem_II    |Alt_m(Δ⁸G)| ≤ P₀R₀ + (2aB·R₁ + B·R₂)   (exact coefficient bounds of VRemII)
    rd_le     1000·R_d ≤ 420, 5100, 68000              (VRemGeo.geo_d and VRemC)
    marg_II   (xo² + (a·xo + a)) + (P₀R₀ + (2aB·R₁ + B·R₂)) ≤ gP   (VHeadIIb.head_IIb)
    tail_IIb  0 ≤ 2·Alt_m + bd                          (VTailPos.tail_pos with the far head VFarII.far_II)
  Lean 4 core only, no axioms.
-/
import ym.VFarII
import ym.VHeadIIb
import ym.VRemII
import ym.VRemC
import ym.VTailPos
import ym.RingZ

namespace VTailII

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem u_split (Z : R) (a xo : Nat) : pwR K Z (2 * (a + xo) + 1) = K.mul (pwR K Z (2 * a)) (pwR K Z (2 * xo + 1)) := by
  have n : 2 * (a + xo) + 1 = 2 * a + (2 * xo + 1) := by lib_nat
  rw [n, GKS.pwR_add K Z (2 * a) (2 * xo + 1)]

theorem bq_eq (w y Z : R) : VHeadIIb.Bq K w y Z = VPairTheta2.cB K (K.mul w y) (K.mul (K.mul (K.mul w y) (K.mul w y)) (K.mul Z Z)) := rfl

set_option maxHeartbeats 0 in
theorem pq_eq (w y Z : R) (a xo : Nat) : VHeadIIb.Pq K w y Z (cN K a) (cN K xo) = VRemII.P0 K (K.mul w y) Z a xo := by
  unfold VHeadIIb.Pq VHeadIIb.Bq VRemII.P0 VRemP.mid VRemP.lst VPairTheta2.cB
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
structure Reg (x : R) (a : Nat) : Prop where
  a31 : 31 ≤ a
  w4 : O.le (cN K 4) (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a)))
  w7 : O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)
  x0 : O.le K.zero x
  x1 : O.le (K.mul (cN K 100) x) K.one
  xx : O.le x K.one

theorem u_le (h1 : O.le K.zero K.one) (x : R) (a xo : Nat) (H : Reg K O x a) :
    O.le K.zero (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) ∧ O.le (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) K.one ∧
    O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (cN K 7) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have y0 := AreaLower.pw_nn K O _ z0 h1 (2 * xo + 1)
  have y1 := HeatClass.pw_le_one K O _ z0 z1 (2 * xo + 1)
  refine ⟨AreaLower.pw_nn K O _ z0 h1 _, HeatClass.pw_le_one K O _ z0 z1 _, ?_⟩
  rw [u_split K _ a xo]
  have t := PolyMono.mul_le_left K O (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) w0) y1
  have e : K.mul (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) K.one = K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a)) := by
    generalize K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a)) = p
    lib_ring
  have e2 : K.mul (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (pwR K (K.add K.one (K.neg x)) (2 * xo + 1)) =
      K.mul (cN K 10) (K.mul (pwR K (K.add K.one (K.neg x)) (2 * a)) (pwR K (K.add K.one (K.neg x)) (2 * xo + 1))) := by
    generalize pwR K (K.add K.one (K.neg x)) (2 * a) = p
    generalize pwR K (K.add K.one (K.neg x)) (2 * xo + 1) = q
    generalize cN K 10 = c
    lib_ring
  rw [e, e2] at t
  exact O.le_trans _ _ _ t H.w7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **the Boole-8 remainder on region II** with the exact coefficient bounds -/
theorem rem_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (H : Reg K O x a) :
    VRemP.Ab K O (rr K x a xo m) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K (K.add K.one (K.neg x)) (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) 8) m) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have U := u_le K O h1 x a xo H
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

/-- the box of VRemC for y = 1 − w -/
theorem box (h1 : O.le K.zero K.one) (x : R) (a : Nat) (H : Reg K O x a) :
    VRemC.Box K O (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) x := by
  have v4 := VHPart.le_sub K O _ _ H.w4
  have v7 := VHPart.le_sub K O _ _ H.w7
  generalize pwR K (K.add K.one (K.neg x)) (2 * a) = w at v4 v7
  refine ⟨?_, ?_, H.x0, H.x1⟩
  · apply VThetaLo.le_of_sub_nn K O
    have e : K.add (K.mul (cN K 10) (K.add K.one (K.neg w))) (K.neg (cN K 3)) = K.add (cN K 7) (K.neg (K.mul (cN K 10) w)) := by
      unfold SU2Char.cN
      ring_z
    rw [e]
    exact v7
  · apply VThetaLo.le_of_sub_nn K O
    have e : K.add (cN K 6) (K.neg (K.mul (cN K 10) (K.add K.one (K.neg w)))) = K.add (K.mul (cN K 10) w) (K.neg (cN K 4)) := by
      unfold SU2Char.cN
      ring_z
    rw [e]
    exact v4

/-- **1000·R_d ≤ C_d** on region IIb -/
theorem rd_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a m : Nat) (H : Reg K O x a) :
    O.le (K.mul (cN K 1000) (VRemI.R0 K x a m)) (cN K 420) ∧ O.le (K.mul (cN K 1000) (VRemI.R1 K x a m)) (cN K 5100) ∧
    O.le (K.mul (cN K 1000) (VRemI.R2 K x a m)) (cN K 68000) := by
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have B := box K O h1 x a H
  have g0 := VRemGeo.geo0 K O h1 _ x w0 w1 H.x0 H.xx m
  have g1 := VRemGeo.geo1 K O h1 _ x w0 w1 H.x0 H.xx m
  have g2 := VRemGeo.geo2 K O h1 _ x w0 w1 H.x0 H.xx m
  rw [N0BandM.pwR_pw K _ 9] at g0
  rw [N0BandM.pwR_pw K _ 10] at g1
  rw [N0BandM.pwR_pw K _ 11] at g2
  exact ⟨VRemC.R0_le K O h1 h10 _ x _ B g0, VRemC.R1_le K O h1 h10 _ x _ B g1, VRemC.R2_le K O h1 h10 _ x _ B g2⟩

/-- the room left for the far head -/
def qq (a xo : Nat) : R := K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))

set_option maxHeartbeats 0 in
/-- **the margin on region IIb**: far-head room plus the remainder bound is at most gP -/
theorem marg_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (H : Reg K O x a) :
    O.le (K.add (qq K a xo) (rr K x a xo m)) (VH8Poly.gP K (K.add K.one (K.neg x)) a xo) := by
  have hh := VHeadIIb.head_IIb K O h1 h10 x a xo H.a31 H.w4 H.w7 H.x0 H.x1 H.xx
  rw [show LibRing.sub K K.one x = K.add K.one (K.neg x) from rfl] at hh
  unfold VHeadIIb.rm at hh
  rw [pq_eq, bq_eq, ← u_split K _ a xo] at hh
  have z0 := VRemI.z_nn K O x H.xx
  have z1 := VRemI.z_le K O x H.x0
  have U := u_le K O h1 x a xo H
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
  have R := rd_le K O h1 h10 x a m H
  have rc := VRemII.rem_c K O h1 420 5100 68000 _ _ _ _ _ _ P0n q0 hB R.1 R.2.1 R.2.2
  -- 1000·(qq + rr) ≤ rm ≤ 1000·gP
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 1000) (qq K a xo))) rc
  unfold qq at s
  unfold rr qq
  have p1000 : Pos K O (cN K 1000) := B2Box.pos_succ K O h1 h10 999
  apply O.pos_cancel _ _ _ p1000.1 p1000.2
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
  have e1 : K.mul (K.add (K.add (K.mul X X) (K.add (K.mul A X) A)) (K.add (K.mul P r0) (K.add (K.mul (K.mul (K.mul (cN K 2) A) B) r1) (K.mul B r2)))) (cN K 1000) =
      K.add (K.mul (cN K 1000) (K.add (K.mul X X) (K.add (K.mul A X) A))) (K.mul (cN K 1000) (K.add (K.mul P r0) (K.add (K.mul (K.mul (K.mul (cN K 2) A) B) r1) (K.mul B r2)))) := by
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
/-- **the pair tail bracket is nonnegative on region IIb** -/
theorem tail_IIb (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a)
    (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero
      (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K (K.add K.one (K.neg x)) (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (a + k)) (VFarI.mF a)))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K (K.add K.one (K.neg x)) (a + xo) a))
        (K.mul (K.add (K.add (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1))) (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)))
          (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) a))))
        (K.mul (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (VPairTheta.Ff K (K.add K.one (K.neg x)) ((a + xo) + 2) (a + 1))))) :=
  VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a) (qq K a xo) (rr K x a xo (VFarI.mF a))
    (marg_II K O h1 h10 x a xo (VFarI.mF a) H)
    (VFarII.far_II K O h1 h10 x H.x0 H.xx (x2 K O h1 x H.x0 H.x1) a xo H.a31 H.w7)
    (rem_II K O h1 h10 x a xo (VFarI.mF a) H)

end VTailII

#print axioms VTailII.u_split
#print axioms VTailII.bq_eq
#print axioms VTailII.pq_eq
#print axioms VTailII.u_le
#print axioms VTailII.rem_II
#print axioms VTailII.box
#print axioms VTailII.rd_le
#print axioms VTailII.marg_II
#print axioms VTailII.x2
#print axioms VTailII.tail_IIb
