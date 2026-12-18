/-
  ym/WCover — T45, W-pos, pair route, covering of the regions: away from region I (50·a·x ≥ 9) the weight
  w = (1 − x)^(2a) is at most 7/10, so the regions I (u = a·x ≤ 9/50) and II (w ≤ 7/10) cover everything.
    sq_le   0 ≤ p ≤ q  ⇒  p² ≤ q²
    w_u     9 ≤ 50·a·x, a·x ≤ 1  ⇒  10·(1 − x)^(2a) ≤ 7
            (second order Bernoulli 2·(1 − x)^a ≤ 2 − 2u + u² = F, 2500·F ≤ 4181 as 4181 − 2500F = (50u − 9)(91 − 50u),
             and 10·4181² < 28·2500²)
    w_le    the same for every a, given 100·x ≤ 1 (induction on a: w decreases in a)
  Lean 4 core only, no axioms.
-/
import ym.VRemI
import ym.GKS
import ym.RingZ
import ym.HeatClass
import ym.AreaLower
import ym.R2aAbs
import ym.HeatGoodL
import ym.VThetaLo
import ym.VHPart
import ym.B2Box

namespace WCover

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- squares are monotone on the nonnegative side -/
theorem sq_le (p q : R) (hp : O.le K.zero p) (h : O.le p q) : O.le (K.mul p p) (K.mul q q) := by
  have a1 := O.mul_le_mul_right _ _ p h hp
  have a2 := O.mul_le_mul_right _ _ q h (O.le_trans _ _ _ hp h)
  rw [K.mul_comm p q] at a2
  exact O.le_trans _ _ _ a1 a2

set_option maxHeartbeats 0 in
/-- **w ≤ 7/10 when 9/50 ≤ a·x ≤ 1** -/
theorem w_u (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a : Nat)
    (h9 : O.le (cN K 9) (K.mul (cN K 50) (K.mul (cN K a) x))) (hu1 : O.le (K.mul (cN K a) x) K.one) :
    O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7) := by
  have s := VRemI.sq_up K O h1 x hx hx1 a
  have e2 : 2 * a = a + a := by lib_nat
  have eW : pwR K (K.add K.one (K.neg x)) (2 * a) =
      K.mul (pwR K (K.add K.one (K.neg x)) a) (pwR K (K.add K.one (K.neg x)) a) := by
    rw [e2]
    exact GKS.pwR_add K _ a a
  rw [eW]
  have Y0 := AreaLower.pw_nn K O (K.add K.one (K.neg x)) (VRemI.z_nn K O x hx1) h1 a
  generalize pwR K (K.add K.one (K.neg x)) a = Y at s Y0 ⊢
  generalize K.mul (cN K a) x = u at s h9 hu1
  have hT : O.le (K.add Y Y) (K.add (K.add (K.add K.one K.one) (K.mul u u)) (K.neg (K.add u u))) := by
    apply VThetaLo.le_of_sub_nn K O
    have q := VHPart.le_sub K O _ _ s
    exact O.le_trans _ _ _ q (R2aAbs.leq K O _ _ (by lib_ring))
  have T0 : O.le K.zero (K.add Y Y) := HeatGoodL.add_nn K O _ _ Y0 Y0
  have F0 : O.le K.zero (K.add (K.add (K.add K.one K.one) (K.mul u u)) (K.neg (K.add u u))) := O.le_trans _ _ _ T0 hT
  have f1 := VHPart.le_sub K O _ _ h9
  have m50 := O.mul_le_mul_right _ _ (cN K 50) hu1 (B2Box.cN_nn K O h1 50)
  have f2' := HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ m50) (B2Box.cN_nn K O h1 41)
  have f2 : O.le K.zero (K.add (cN K 91) (K.neg (K.mul (cN K 50) u))) := by
    refine O.le_trans _ _ _ f2' (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have P := O.mul_nonneg _ _ f1 f2
  have hF : O.le (K.mul (cN K 2500) (K.add (K.add (K.add K.one K.one) (K.mul u u)) (K.neg (K.add u u)))) (cN K 4181) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ P (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have s1 := sq_le K O _ _ T0 hT
  have s2 := sq_le K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2500) F0) hF
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 25000000) _ (B2Box.pos_succ K O h1 h10 24999999)
  have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) (VHPart.le_sub K O _ _ s2))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 62500000) (VHPart.le_sub K O _ _ s1))) (B2Box.cN_nn K O h1 192390)
  refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

/-- `cN K 0 · x = 0` -/
theorem z_mul (x : R) : K.mul (cN K 50) (K.mul (cN K 0) x) = K.zero := by
  show K.mul (cN K 50) (K.mul K.zero x) = K.zero
  lib_ring

/-- **w ≤ 7/10 away from region I**, every a -/
theorem w_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) : ∀ a : Nat,
    O.le (cN K 9) (K.mul (cN K 50) (K.mul (cN K a) x)) →
    O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)
  | 0, h => by
    rw [z_mul K x] at h
    exact absurd (O.le_antisymm _ _ h (B2Box.cN_nn K O h1 9)) (B2Box.pos_succ K O h1 h10 8).2
  | a + 1, h => by
    cases O.le_total (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9) with
    | inl hs =>
      apply w_u K O h1 h10 x hx hx1 (a + 1) h
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O (cN K 50) _ (B2Box.pos_succ K O h1 h10 49)
      have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
        (VHPart.le_sub K O _ _ hs) (VHPart.le_sub K O _ _ hx100))
        (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 50) hx)) (B2Box.cN_nn K O h1 40)
      refine O.le_trans _ _ _ sum (R2aAbs.leq K O _ _ ?_)
      rw [SU2Char.cN_add K a 1]
      generalize cN K a = c
      unfold SU2Char.cN
      ring_z
    | inr hs =>
      have ih := w_le h1 h10 x hx hx1 hx100 a hs
      have e : 2 * (a + 1) = 2 * a + 2 := by lib_nat
      rw [e, GKS.pwR_add K _ (2 * a) 2]
      have z0 := VRemI.z_nn K O x hx1
      have q2 := HeatClass.pw_le_one K O _ z0 (VRemI.z_le K O x hx) 2
      have w0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) (AreaLower.pw_nn K O _ z0 h1 (2 * a))
      have m := O.mul_le_mul_right _ _ _ q2 w0
      generalize pwR K (K.add K.one (K.neg x)) (2 * a) = W at ih m w0 ⊢
      generalize pwR K (K.add K.one (K.neg x)) 2 = Q at m
      refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) m) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) ih)
      · lib_ring
      · lib_ring

end WCover

#print axioms WCover.sq_le
#print axioms WCover.w_u
#print axioms WCover.z_mul
#print axioms WCover.w_le

