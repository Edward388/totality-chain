/-
  ym/VRemP — T45, W-pos, pair route, step e9a: the three coefficients of the quadratic weight of the pair tail.
  With U = Z^{2M+1}, V = U²Z², M = a + xo, 0 ≤ 1 − U ≤ d, 1 − Z = x:
    B_abs    |B| ≤ d² + 2x                                    (B = 1 − 2U + V = (1 − U)² − U²(1 − Z²))
    p0_eq    A − B·a² = B·(M² − a²) − (4M·U(1 − UZ²) + 2U(1 − 2UZ²))
    p0_abs   |A − B·a²| ≤ (d² + 2x)(xo² + 2a·xo) + (4M(d + 2x) + 2)
    p1_abs   |−2a·B| ≤ 2a·(d² + 2x),   p2_abs   |−B| ≤ d² + 2x
  These are the bounds c₀, c₁, c₂ used in VPairRem.rem_P.  Lean 4 core only, no axioms.
-/
import ym.VPairRem
import ym.VPairTheta2
import ym.SU2CharExp
import ym.PolyMono
import ym.B2Box
import ym.HeatGoodL
import ym.VHPart
import ym.VThetaLo

namespace VRemP

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- |X| ≤ b -/
def Ab (b X : R) : Prop := O.le (K.neg b) X ∧ O.le X b

theorem ab_neg (b X : R) (h : Ab K O b X) : Ab K O b (K.neg X) := by
  have s1 := O.add_le_add _ _ _ _ h.1 (O.le_refl (K.add b (K.neg X)))
  have s2 := O.add_le_add _ _ _ _ h.2 (O.le_refl (K.add (K.neg b) (K.neg X)))
  have e1 : K.add (K.neg b) (K.add b (K.neg X)) = K.neg X := by lib_ring
  have e2 : K.add X (K.add b (K.neg X)) = b := by lib_ring
  have e3 : K.add X (K.add (K.neg b) (K.neg X)) = K.neg b := by lib_ring
  have e4 : K.add b (K.add (K.neg b) (K.neg X)) = K.neg X := by lib_ring
  rw [e1, e2] at s1
  rw [e3, e4] at s2
  exact ⟨s2, s1⟩

/-- −l ≤ X ≤ u, 0 ≤ l, 0 ≤ u ⇒ |X| ≤ u + l -/
theorem ab_of (l u X : R) (hl0 : O.le K.zero l) (hu0 : O.le K.zero u) (hl : O.le (K.neg l) X) (hu : O.le X u) :
    Ab K O (K.add u l) X := by
  have s1 := O.add_le_add _ _ _ _ hu hl0
  have e1 : K.add X K.zero = X := by lib_ring
  rw [e1] at s1
  have s2 := O.add_le_add _ _ _ _ (O.le_refl (K.neg (K.add u l))) hu0
  have e2 : K.add (K.neg (K.add u l)) K.zero = K.neg (K.add u l) := by lib_ring
  have e3 : K.add (K.neg (K.add u l)) u = K.neg l := by lib_ring
  rw [e2, e3] at s2
  exact ⟨O.le_trans _ _ _ s2 hl, s1⟩

/-- 0 ≤ X ≤ b ⇒ |X| ≤ b -/
theorem ab_nn (b X : R) (h0 : O.le K.zero X) (h : O.le X b) : Ab K O b X := by
  have b0 := O.le_trans _ _ _ h0 h
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.neg b)) b0
  have e1 : K.add (K.neg b) K.zero = K.neg b := by lib_ring
  have e2 : K.add (K.neg b) b = K.zero := by lib_ring
  rw [e1, e2] at s
  exact ⟨O.le_trans _ _ _ s h0, h⟩

/-- 0 ≤ a ≤ 1, 0 ≤ b ⇒ a·b ≤ b -/
theorem mul_le_r (a b : R) (ha : O.le a K.one) (hb : O.le K.zero b) : O.le (K.mul a b) b := by
  have s := O.mul_le_mul_right _ _ b ha hb
  rw [K.one_mul] at s
  exact s

/-- the data: U, Z in [0, 1], 1 − U ≤ d -/
structure Dat (U Z d : R) : Prop where
  U0 : O.le K.zero U
  U1 : O.le U K.one
  Z0 : O.le K.zero Z
  Z1 : O.le Z K.one
  hd : O.le (K.add K.one (K.neg U)) d

/-- 0 ≤ 1 − Z² ≤ 2(1 − Z) -/
theorem eps (Z : R) (Z0 : O.le K.zero Z) (Z1 : O.le Z K.one) :
    O.le K.zero (K.add K.one (K.neg (K.mul Z Z))) ∧
    O.le (K.add K.one (K.neg (K.mul Z Z))) (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z))) := by
  have x0 := VHPart.le_sub K O _ _ Z1
  have m1 := O.mul_nonneg _ _ x0 Z0
  have m2 := O.mul_nonneg _ _ x0 x0
  refine ⟨?_, ?_⟩
  · have s := O.add_le_add _ _ _ _ x0 m1
    have e0 : K.add K.zero K.zero = K.zero := by lib_ring
    have e : K.add (K.add K.one (K.neg Z)) (K.mul (K.add K.one (K.neg Z)) Z) = K.add K.one (K.neg (K.mul Z Z)) := by lib_ring
    rw [e0, e] at s
    exact s
  · apply VThetaLo.le_of_sub_nn K O
    have e : K.add (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z))) (K.neg (K.add K.one (K.neg (K.mul Z Z))))
        = K.mul (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)) := by lib_ring
    rw [e]
    exact m2

/-- the bound of |B| -/
def bB (d Z : R) : R := K.add (K.mul d d) (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)))

theorem sq_le (a b : R) (ha : O.le K.zero a) (h : O.le a b) : O.le (K.mul a a) (K.mul b b) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ a h ha) (PolyMono.mul_le_left K O b _ _ (O.le_trans _ _ _ ha h) h)

theorem B_abs (U Z d : R) (D : Dat K O U Z d) :
    Ab K O (bB K d Z) (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))) := by
  have y0 := VHPart.le_sub K O _ _ D.U1
  have ep := eps K O Z D.Z0 D.Z1
  have x0 := O.le_trans _ _ _ ep.1 ep.2
  have uu0 := O.mul_nonneg _ _ D.U0 D.U0
  have uu1 : O.le (K.mul U U) K.one := O.le_trans _ _ _ (mul_le_r K O U U D.U1 D.U0) D.U1
  have sq := sq_le K O _ _ y0 D.hd
  have dd0 := O.le_trans _ _ _ (O.mul_nonneg _ _ y0 y0) sq
  have r0 := O.mul_nonneg _ _ uu0 ep.1
  have r1 := O.le_trans _ _ _ (mul_le_r K O _ _ uu1 ep.1) ep.2
  have e : VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z)) =
      K.add (K.mul (K.add K.one (K.neg U)) (K.add K.one (K.neg U)))
        (K.neg (K.mul (K.mul U U) (K.add K.one (K.neg (K.mul Z Z))))) := by
    unfold VPairTheta2.cB
    lib_ring
  rw [e]
  unfold bB
  generalize K.mul (K.mul U U) (K.add K.one (K.neg (K.mul Z Z))) = r at r0 r1 ⊢
  have s0 := O.mul_nonneg _ _ y0 y0
  generalize K.mul (K.add K.one (K.neg U)) (K.add K.one (K.neg U)) = s at sq s0 ⊢
  generalize K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)) = t at r1 x0 ⊢
  refine ab_of K O t _ _ x0 dd0 ?_ ?_
  · apply VThetaLo.le_of_sub_nn K O
    have q := O.add_le_add _ _ _ _ s0 (VHPart.le_sub K O _ _ r1)
    have e0 : K.add K.zero K.zero = K.zero := by lib_ring
    have e1 : K.add s (K.add t (K.neg r)) = K.add (K.add s (K.neg r)) (K.neg (K.neg t)) := by lib_ring
    rw [e0, e1] at q
    exact q
  · apply VThetaLo.le_of_sub_nn K O
    have q := O.add_le_add _ _ _ _ r0 (VHPart.le_sub K O _ _ sq)
    generalize K.mul d d = w at q ⊢
    have e0 : K.add K.zero K.zero = K.zero := by lib_ring
    have e1 : K.add r (K.add w (K.neg s)) = K.add w (K.neg (K.add s (K.neg r))) := by lib_ring
    rw [e0, e1] at q
    exact q

theorem p2_abs (U Z d : R) (D : Dat K O U Z d) :
    Ab K O (bB K d Z) (K.neg (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z)))) :=
  ab_neg K O _ _ (B_abs K O U Z d D)

theorem p1_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (U Z d : R) (D : Dat K O U Z d) (a : Nat) :
    Ab K O (K.mul (K.mul (cN K 2) (cN K a)) (bB K d Z))
      (K.neg (K.mul (K.mul (cN K 2) (cN K a)) (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))))) := by
  have c0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 a)
  exact ab_neg K O _ _ (VPairRem.abs_scale K O h1 h10 _ _ _ _ (B_abs K O U Z d D) (ab_nn K O _ _ c0 (O.le_refl _)))

/-- the middle part 4M·U(1 − UZ²) and the last part 2U(1 − 2UZ²) -/
def mid (U Z cM : R) : R :=
  K.mul (K.mul (cN K 4) cM) (K.mul U (K.add K.one (K.neg (K.mul U (K.mul Z Z)))))

def lst (U Z : R) : R :=
  K.mul (K.add U U) (K.add K.one (K.neg (K.add (K.mul U (K.mul Z Z)) (K.mul U (K.mul Z Z)))))

theorem mid_abs (U Z d cM : R) (D : Dat K O U Z d) (h1 : O.le K.zero K.one) (hM : O.le K.zero cM) :
    Ab K O (K.mul (K.mul (cN K 4) cM) (K.add d (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z))))) (mid K U Z cM) := by
  have y0 := VHPart.le_sub K O _ _ D.U1
  have ep := eps K O Z D.Z0 D.Z1
  have c0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) hM
  have e : K.add K.one (K.neg (K.mul U (K.mul Z Z)))
      = K.add (K.add K.one (K.neg U)) (K.mul U (K.add K.one (K.neg (K.mul Z Z)))) := by lib_ring
  have n0 : O.le K.zero (K.add K.one (K.neg (K.mul U (K.mul Z Z)))) := by
    rw [e]
    exact HeatGoodL.add_nn K O _ _ y0 (O.mul_nonneg _ _ D.U0 ep.1)
  have n1 : O.le (K.add K.one (K.neg (K.mul U (K.mul Z Z)))) (K.add d (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)))) := by
    rw [e]
    exact O.add_le_add _ _ _ _ D.hd (O.le_trans _ _ _ (mul_le_r K O _ _ D.U1 ep.1) ep.2)
  unfold mid
  exact ab_nn K O _ _ (O.mul_nonneg _ _ c0 (O.mul_nonneg _ _ D.U0 n0))
    (PolyMono.mul_le_left K O _ _ _ c0 (O.le_trans _ _ _ (mul_le_r K O _ _ D.U1 n0) n1))

theorem lst_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (U Z d : R) (D : Dat K O U Z d) :
    Ab K O (K.mul (K.add K.one K.one) K.one) (lst K U Z) := by
  have zz0 := O.mul_nonneg _ _ D.Z0 D.Z0
  have zz1 : O.le (K.mul Z Z) K.one := O.le_trans _ _ _ (mul_le_r K O Z Z D.Z1 D.Z0) D.Z1
  have c0 := O.mul_nonneg _ _ D.U0 zz0
  have c1 := O.le_trans _ _ _ (mul_le_r K O _ _ D.U1 zz0) zz1
  have u0 := HeatGoodL.add_nn K O _ _ D.U0 D.U0
  have u2 := O.add_le_add _ _ _ _ D.U1 D.U1
  unfold lst
  generalize K.mul U (K.mul Z Z) = c at c0 c1 ⊢
  have hc : O.le (K.neg K.one) (K.add K.one (K.neg (K.add c c))) ∧ O.le (K.add K.one (K.neg (K.add c c))) K.one := by
    refine ⟨?_, ?_⟩
    · apply VThetaLo.le_of_sub_nn K O
      have q := VHPart.le_sub K O _ _ c1
      have q2 := HeatGoodL.add_nn K O _ _ q q
      have e1 : K.add (K.add K.one (K.neg c)) (K.add K.one (K.neg c)) = K.add (K.add K.one (K.neg (K.add c c))) (K.neg (K.neg K.one)) := by lib_ring
      rw [e1] at q2
      exact q2
    · apply VThetaLo.le_of_sub_nn K O
      have q2 := HeatGoodL.add_nn K O _ _ c0 c0
      have e1 : K.add c c = K.add K.one (K.neg (K.add K.one (K.neg (K.add c c)))) := by lib_ring
      rw [e1] at q2
      exact q2
  exact VPairRem.abs_scale K O h1 h10 _ _ _ _ hc (ab_nn K O _ _ u0 u2)

/-- p₀ in separated form -/
theorem p0_eq (U Z : R) (a xo : Nat) :
    K.add (VPairTheta2.cA K U (K.mul (K.mul U U) (K.mul Z Z)) (a + xo))
        (K.neg (K.mul (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))) (K.mul (cN K a) (cN K a)))) =
      K.add (K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.mul (K.mul (cN K 2) (cN K a)) (cN K xo)))
          (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))))
        (K.neg (K.add (mid K U Z (cN K (a + xo))) (lst K U Z))) := by
  unfold VPairTheta2.cA VPairTheta2.cB mid lst
  rw [SU2CharExp.cN_mul K (a + xo) (a + xo), SU2CharExp.cN_mul K (a + xo + 1) (a + xo + 1),
    SU2CharExp.cN_mul K (a + xo + 2) (a + xo + 2), SU2Char.cN_add K (a + xo) 1, SU2Char.cN_add K (a + xo) 2,
    SU2Char.cN_add K a xo]
  generalize cN K a = α
  generalize cN K xo = ξ
  have c1 : cN K 1 = K.one := by
    show K.add K.one K.zero = K.one
    lib_ring
  have c2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have c4 : cN K 4 = K.add K.one (K.add K.one (K.add K.one K.one)) := by
    show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = _
    lib_ring
  rw [c1, c2, c4]
  lib_ring

/-- the bound of |p₀| -/
def bP (d Z : R) (a xo : Nat) : R :=
  K.add (K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.mul (K.mul (cN K 2) (cN K a)) (cN K xo))) (bB K d Z))
    (K.add (K.mul (K.mul (cN K 4) (cN K (a + xo))) (K.add d (K.add (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)))))
      (K.mul (K.add K.one K.one) K.one))

theorem p0_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (U Z d : R) (D : Dat K O U Z d) (a xo : Nat) :
    Ab K O (bP K d Z a xo) (K.add (VPairTheta2.cA K U (K.mul (K.mul U U) (K.mul Z Z)) (a + xo))
        (K.neg (K.mul (VPairTheta2.cB K U (K.mul (K.mul U U) (K.mul Z Z))) (K.mul (cN K a) (cN K a))))) := by
  rw [p0_eq]
  have nx := B2Box.cN_nn K O h1 xo
  have c0 := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nx nx)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 a)) nx)
  have m1 := VPairRem.abs_scale K O h1 h10 _ _ _ _ (B_abs K O U Z d D) (ab_nn K O _ _ c0 (O.le_refl _))
  have m2 := VPairRem.add_abs K O _ _ _ _ (mid_abs K O U Z d (cN K (a + xo)) D h1 (B2Box.cN_nn K O h1 (a + xo)))
    (lst_abs K O h1 h10 U Z d D)
  exact VPairRem.add_abs K O _ _ _ _ m1 (ab_neg K O _ _ m2)

end VRemP

#print axioms VRemP.eps
#print axioms VRemP.B_abs
#print axioms VRemP.p0_eq
#print axioms VRemP.p0_abs
#print axioms VRemP.p1_abs
#print axioms VRemP.p2_abs
