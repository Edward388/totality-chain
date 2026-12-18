/-
  ym/YCover — T45, W-pos, pair route, region I-b: on t = xo·x ≥ 1/4 the second pair variable y = (1 − x)^(2xo+1)
  is at most 5/8 (the box of the I-b head certificate).
    y_t     1 ≤ 4t, t ≤ 1  ⇒  8·(1 − x)^(2n+1) ≤ 5     (t = n·x; second order Bernoulli 2Y ≤ F = 2 − 2t + t²,
            25 − 16F = (4t − 1)(7 − 4t), 256·(5 − 8Y²) = 2(625 − (16F)²) + 512(F² − (2Y)²) + 30)
    y_le    the same for every n, given 100·x ≤ 1 (induction on n: y decreases in n)
  Lean 4 core only, no axioms.
-/
import ym.WCover

namespace YCover

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem y_eq (Z : R) (n : Nat) : pwR K Z (2 * n + 1) = K.mul (K.mul (pwR K Z n) (pwR K Z n)) Z := by
  have e : pwR K Z (2 * n + 1) = K.mul (pwR K Z (2 * n)) Z := rfl
  have e2 : 2 * n = n + n := by lib_nat
  rw [e, e2, GKS.pwR_add K _ n n]

set_option maxHeartbeats 0 in
/-- **y ≤ 5/8 when 1/4 ≤ n·x ≤ 1** -/
theorem y_t (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (n : Nat)
    (h4 : O.le K.one (K.mul (cN K 4) (K.mul (cN K n) x))) (ht1 : O.le (K.mul (cN K n) x) K.one) :
    O.le (K.mul (cN K 8) (pwR K (K.add K.one (K.neg x)) (2 * n + 1))) (cN K 5) := by
  have s := VRemI.sq_up K O h1 x hx hx1 n
  rw [y_eq K]
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have Y0 := AreaLower.pw_nn K O (K.add K.one (K.neg x)) z0 h1 n
  generalize pwR K (K.add K.one (K.neg x)) n = Y at s Y0 ⊢
  generalize K.add K.one (K.neg x) = Z at z0 z1 ⊢
  generalize K.mul (cN K n) x = t at s h4 ht1
  have hT : O.le (K.add Y Y) (K.add (K.add (K.add K.one K.one) (K.mul t t)) (K.neg (K.add t t))) := by
    apply VThetaLo.le_of_sub_nn K O
    have q := VHPart.le_sub K O _ _ s
    exact O.le_trans _ _ _ q (R2aAbs.leq K O _ _ (by lib_ring))
  have T0 : O.le K.zero (K.add Y Y) := HeatGoodL.add_nn K O _ _ Y0 Y0
  have F0 : O.le K.zero (K.add (K.add (K.add K.one K.one) (K.mul t t)) (K.neg (K.add t t))) := O.le_trans _ _ _ T0 hT
  have f1 := VHPart.le_sub K O _ _ h4
  have m4 := O.mul_le_mul_right _ _ (cN K 4) ht1 (B2Box.cN_nn K O h1 4)
  have f2' := HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ m4) (B2Box.cN_nn K O h1 3)
  have f2 : O.le K.zero (K.add (cN K 7) (K.neg (K.mul (cN K 4) t))) := by
    refine O.le_trans _ _ _ f2' (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have P := O.mul_nonneg _ _ f1 f2
  have hF : O.le (K.mul (cN K 16) (K.add (K.add (K.add K.one K.one) (K.mul t t)) (K.neg (K.add t t)))) (cN K 25) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ P (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have s1 := WCover.sq_le K O _ _ T0 hT
  have s2 := WCover.sq_le K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) F0) hF
  have yy : O.le (K.mul (cN K 8) (K.mul Y Y)) (cN K 5) := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 256) _ (B2Box.pos_succ K O h1 h10 255)
    have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (VHPart.le_sub K O _ _ s2))
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 512) (VHPart.le_sub K O _ _ s1))) (B2Box.cN_nn K O h1 30)
    refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have yz := O.mul_le_mul_right _ _ _ z1 (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) (O.mul_nonneg _ _ Y0 Y0))
  refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) yz) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) yy)
  · lib_ring
  · lib_ring

/-- `cN K 0 · x = 0` -/
theorem z_mul (x : R) : K.mul (cN K 4) (K.mul (cN K 0) x) = K.zero := by
  show K.mul (cN K 4) (K.mul K.zero x) = K.zero
  lib_ring

/-- **y ≤ 5/8 on t ≥ 1/4**, every n -/
theorem y_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) : ∀ n : Nat,
    O.le K.one (K.mul (cN K 4) (K.mul (cN K n) x)) →
    O.le (K.mul (cN K 8) (pwR K (K.add K.one (K.neg x)) (2 * n + 1))) (cN K 5)
  | 0, h => by
    rw [z_mul K x] at h
    exact absurd (O.le_antisymm _ _ h h1) h10
  | n + 1, h => by
    cases O.le_total (K.mul (cN K 4) (K.mul (cN K n) x)) K.one with
    | inl hs =>
      apply y_t K O h1 h10 x hx hx1 (n + 1) h
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O (cN K 100) _ (B2Box.pos_succ K O h1 h10 99)
      have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
        (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 25) (VHPart.le_sub K O _ _ hs))
        (VHPart.le_sub K O _ _ hx100)) (B2Box.cN_nn K O h1 74)
      refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
      rw [SU2Char.cN_add K n 1]
      generalize cN K n = c
      unfold SU2Char.cN
      ring_z
    | inr hs =>
      have ih := y_le h1 h10 x hx hx1 hx100 n hs
      have e : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by lib_nat
      rw [e, GKS.pwR_add K _ (2 * n + 1) 2]
      have z0 := VRemI.z_nn K O x hx1
      have q2 := HeatClass.pw_le_one K O _ z0 (VRemI.z_le K O x hx) 2
      have w0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) (AreaLower.pw_nn K O _ z0 h1 (2 * n + 1))
      have m := O.mul_le_mul_right _ _ _ q2 w0
      generalize pwR K (K.add K.one (K.neg x)) (2 * n + 1) = W at ih m w0 ⊢
      generalize pwR K (K.add K.one (K.neg x)) 2 = Q at m
      refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) m) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) ih)
      · lib_ring
      · lib_ring

end YCover

#print axioms YCover.y_eq
#print axioms YCover.y_t
#print axioms YCover.z_mul
#print axioms YCover.y_le
