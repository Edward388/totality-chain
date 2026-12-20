/-
  ym/VTzPair — T45, W-pos, pair route for large L: the pair E(α_L, A_L(0), α_{L+1}, A_{L+1}(0)) is nonnegative for even
  L ≥ 30, M = L + 1 + xo, Z = 1 − x, on the remaining range 1/100 ≤ x < 1 (VPairInf has x ≤ 1/100 and 3 ≤ (L+1)²x):
    pos_x    1 ≤ 100x  ⇒  x > 0
    three    1 ≤ 100x, m ≥ 30  ⇒  3 ≤ m·(m·x)
    A_nn1    cA ≥ 0: VPairA.A_core for 100x ≤ 19; for 100x ≥ 19, 4U ≤ 1 and (M+1)² ≤ 2M² suffice
    E_gen    E ≥ 0 from cA, cB ≥ 0 and a nonnegative tail bracket for all large m (the theta error is removed as in VPairInf)
    Ec_nn    **0 ≤ E** for 1 ≤ 100x
  Lean 4 core only, no axioms.
-/
import ym.VTzTail
import ym.VPairInf

namespace VTzPair

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pos_x (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx99 : O.le K.one (K.mul (cN K 100) x)) : Pos K O x := by
  refine ⟨hx, fun e => h10 (O.le_antisymm _ _ ?_ h1)⟩
  rw [e] at hx99
  refine O.le_trans _ _ _ hx99 (R2aAbs.leq K O _ _ ?_)
  generalize cN K 100 = c
  lib_ring

/-- 100·(1 − x) ≤ 99 -/
theorem z99 (x : R) (hx99 : O.le K.one (K.mul (cN K 100) x)) : O.le (K.mul (cN K 100) (K.add K.one (K.neg x))) (cN K 99) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hx99) (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

theorem three (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx99 : O.le K.one (K.mul (cN K 100) x))
    (m : Nat) (hm : 30 ≤ m) : O.le (cN K 3) (K.mul (cN K m) (K.mul (cN K m) x)) := by
  have n : 300 ≤ m * m := Nat.le_trans (by decide) (Nat.mul_le_mul hm hm)
  have a := O.mul_le_mul_right _ _ x (SU2CharExp.cN_mono K O h1 _ _ n) hx
  have b := PolyMono.mul_le_left K O (cN K 3) _ _ (B2Box.cN_nn K O h1 3) hx99
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_))))
  · generalize cN K 3 = c
    lib_ring
  · rw [show (300 : Nat) = 3 * 100 from rfl, SU2CharExp.cN_mul]
    generalize cN K 3 = c
    generalize cN K 100 = d
    lib_ring
  · rw [SU2CharExp.cN_mul]
    generalize cN K m = c
    lib_ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **cA ≥ 0 for x ≥ 1/100** -/
theorem A_nn1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (r : Nat) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx99 : O.le K.one (K.mul (cN K 100) x)) :
    O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (30 + r) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (30 + r) + 4)) (30 + r)) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  cases O.le_total (K.mul (cN K 100) x) (cN K 19) with
  | inl h19 =>
    have hv := three K O h1 h10 x hx hx99 (30 + r) (Nat.le_add_right 30 r)
    have eM : cN K (30 + r) = K.add (cN K 30) (cN K r) := SU2Char.cN_add K 30 r
    have s := VPairB.one_sub_ge K O h1 (K.add K.one (K.neg x)) z0 z1 (2 * (30 + r) + 1)
    rw [← N0BandM.pwR_pw, VRemI.z_x K x, SU2Char.cN_add K (2 * (30 + r)) 1, SU2CharExp.cN_mul K 2 (30 + r), VRemI.c1, eM] at s
    have v := VPairInf.hv2 K O _ _ hv
    rw [eM] at v
    unfold VPairTheta2.cA
    rw [VRemI.v_eq K (K.add K.one (K.neg x)) (30 + r), SU2CharExp.cN_mul K (30 + r) (30 + r),
      SU2CharExp.cN_mul K (30 + r + 1) (30 + r + 1), SU2CharExp.cN_mul K (30 + r + 2) (30 + r + 2),
      SU2Char.cN_add K (30 + r) 1, SU2Char.cN_add K (30 + r) 2, VRemI.c1, eM]
    have r0 := B2Box.cN_nn K O h1 r
    have mm : O.le K.zero (K.mul (K.add (cN K 30) (cN K r)) (K.add (cN K 30) (cN K r))) := QuatUnit.sq_nn K O _
    refine VPairA.A_core K O h1 h10 (cN K r)
      (K.add (K.mul (K.mul (K.add (cN K 30) (cN K r)) (K.add (cN K 30) (cN K r))) x) (K.neg (cN K 3))) x _ r0
      (VHPart.le_sub K O _ _ v) hx ?_ ?_ s
    · generalize K.mul (K.mul (K.add (cN K 30) (cN K r)) (K.add (cN K 30) (cN K r))) x = y
      generalize cN K 3 = c
      lib_ring
    · apply VThetaLo.le_of_sub_nn K O
      have t := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ mm (VHPart.le_sub K O _ _ h19)) (B2Box.cN_nn K O h1 300)
      refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
      generalize K.mul (K.add (cN K 30) (cN K r)) (K.add (cN K 30) (cN K r)) = m
      have e300 : cN K 300 = K.mul (cN K 100) (cN K 3) := SU2CharExp.cN_mul K 100 3
      rw [e300]
      generalize cN K 100 = c
      generalize cN K 19 = c'
      generalize cN K 3 = c3
      lib_ring
  | inr h19 =>
    have h81 : O.le (K.mul (cN K 100) (K.add K.one (K.neg x))) (cN K 81) := by
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
      unfold SU2Char.cN
      ring_z
    have a := VFarHead.pw_anti K O h1 _ z0 z1 61 (2 * r)
    rw [show 61 + 2 * r = 2 * (30 + r) + 1 by lib_nat] at a
    have n := VTzTail.num K O h1 h10 _ 100 81 61 4 1 z0 h81 (by decide) (by decide)
    rw [VRemI.c1] at n
    have u4 := VHPart.le_sub K O _ _ (O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 4) a) n)
    have u0 := AreaLower.pw_nn K O _ z0 h1 (2 * (30 + r) + 1)
    have v0 := O.mul_nonneg _ _ (AreaLower.pw_nn K O _ z0 h1 (4 * (30 + r) + 4)) (B2Box.cN_nn K O h1 ((30 + r + 2) * (30 + r + 2)))
    have m0 := B2Box.cN_nn K O h1 ((30 + r) * (30 + r))
    have nn := (by intro t; lib_nat : ∀ t : Nat, (3 + t + 1) * (3 + t + 1) + (t * t + 4 * t + 2) = 2 * ((3 + t) * (3 + t))) (27 + r)
    rw [show 3 + (27 + r) = 30 + r by lib_nat] at nn
    have en := congrArg (cN K) nn
    rw [SU2Char.cN_add, SU2CharExp.cN_mul K 2] at en
    have d := O.mul_nonneg _ _ u0 (B2Box.cN_nn K O h1 ((27 + r) * (27 + r) + 4 * (27 + r) + 2))
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ m0 u4) (HeatGoodL.add_nn K O _ _ d d)) v0
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    unfold VPairTheta2.cA
    generalize cN K ((27 + r) * (27 + r) + 4 * (27 + r) + 2) = g at en ⊢
    generalize cN K ((30 + r + 1) * (30 + r + 1)) = h at en ⊢
    generalize cN K ((30 + r) * (30 + r)) = m at en ⊢
    generalize cN K ((30 + r + 2) * (30 + r + 2)) = h2
    generalize pwR K (K.add K.one (K.neg x)) (2 * (30 + r) + 1) = U
    generalize pwR K (K.add K.one (K.neg x)) (4 * (30 + r) + 4) = V
    have eg : g = K.add (K.mul (cN K 2) m) (K.neg h) := by rw [← en]; lib_ring
    rw [eg]
    unfold SU2Char.cN
    ring_z

set_option maxHeartbeats 0 in
/-- the pair is at least minus the theta error -/
theorem E_ge1 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (L xo n : Nat)
    (hs : AltSplit.sgn K L = K.one) (px : Pos K O x) (hx1 : O.le x K.one) (hZ : Pos K O (K.add K.one (K.neg x)))
    (hA : O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)))
    (hB : O.le K.zero (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))))
    (t : O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) (L + 1) xo (n + 1))) :
    O.le (K.neg (VPairInf.Er K (K.add K.one (K.neg x))
        (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo))
        (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))) (L + 1 + n))) (VPairInf.EL K x L xo) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x px.1
  have th := VThetaN.theta_N K O F h1 h10 (K.add K.one (K.neg x)) hZ.2 z0 z1 (O.mul_nonneg _ _ z0 z0)
    (O.le_trans _ _ _ (VRemP.mul_le_r K O _ _ z1 z0) z1) (VPairInf.zz_ne K O h1 x px hx1) (L + 1 + n) _ _ hA hB
  unfold VPairInf.EL
  rw [VPairT.E_T K _ _ _ L (L + 1 + xo) n, hs, K.one_mul]
  have s := O.add_le_add _ _ _ _ th t
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) s
  unfold VPairInf.Er
  generalize K.mul (K.mul (K.add K.one K.one) (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + n) + 1))) _ = e
  lib_ring

set_option maxHeartbeats 0 in
/-- **E ≥ 0 from a nonnegative tail bracket for all m ≥ 10** -/
theorem E_gen (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (x : R) (L xo : Nat) (hs : AltSplit.sgn K L = K.one) (px : Pos K O x) (hx1 : O.le x K.one) (hZ : Pos K O (K.add K.one (K.neg x)))
    (hA : O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)))
    (hB : O.le K.zero (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))))
    (ht : ∀ n, O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) (L + 1) xo (n + 10))) :
    O.le K.zero (VPairInf.EL K x L xo) := by
  cases O.le_total K.zero (VPairInf.EL K x L xo) with
  | inl h => exact h
  | inr h =>
    cases hdec (VPairInf.EL K x L xo) with
    | inl e => rw [e]; exact O.le_refl _
    | inr ne =>
      have nE : O.le K.zero (K.neg (VPairInf.EL K x L xo)) := by
        have t := VHPart.le_sub K O _ _ h
        rw [K.zero_add] at t
        exact t
      have x5 := AreaLower.pw_nn K O x px.1 h1 5
      have x5n := SpecGap.pw_ne K O h1 x px.1 px.2 5
      have dne : K.mul (pwR K x 5) (K.neg (VPairInf.EL K x L xo)) ≠ K.zero := by
        intro z
        have t := O.pos_mul_eq_zero _ _ x5 x5n z
        apply ne
        have e : VPairInf.EL K x L xo = K.neg (K.neg (VPairInf.EL K x L xo)) := by
          generalize VPairInf.EL K x L xo = y
          lib_ring
        rw [e, t]
        lib_ring
      have ⟨j, hj⟩ := harch _ (K.mul (cN K 1250) (K.add
        (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo))
        (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))))) (O.mul_nonneg _ _ x5 nE) dne
      refine absurd ?_ hj
      have g := E_ge1 K O F h1 h10 x L xo (4 * (L + 10) + 5 * j + 9) hs px hx1 hZ hA hB (ht (4 * (L + 10) + 5 * j))
      rw [show L + 1 + (4 * (L + 10) + 5 * j + 9) = (L + 10 + j) * 5 by lib_nat] at g
      have b := VPairInf.err_le K O h1 x _ _ (L + 10 + j) (by
        rw [show L + 10 + j = 1 + (L + 9 + j) by lib_nat]
        exact Nat.le_add_right _ _) px.1 hx1 hA hB
      generalize VPairInf.Er K (K.add K.one (K.neg x)) _ _ ((L + 10 + j) * 5) = e at g b
      have jq := SU2CharExp.cN_mono K O h1 j (L + 10 + j) (Nat.le_add_left _ _)
      have q0 := B2Box.cN_nn K O h1 (L + 10 + j)
      generalize VPairInf.EL K x L xo = y at g nE ⊢
      have ny : O.le (K.neg y) e := by
        have t := VThetaErr.neg_le K O _ _ g
        have q : K.neg (K.neg e) = e := by lib_ring
        rw [q] at t
        exact t
      have s1 := O.mul_le_mul_right _ _ _ jq (O.mul_nonneg _ _ x5 nE)
      have s2 := O.mul_le_mul_right _ _ _ ny (O.mul_nonneg _ _ x5 q0)
      refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s2 b))
      generalize cN K (L + 10 + j) = c
      generalize pwR K x 5 = t
      lib_ring

/-- **the pair (L, L + 1) is nonnegative for x ≥ 1/100** -/
theorem Ec_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (x : R) (L xo : Nat) (hL : 30 ≤ L) (hs : AltSplit.sgn K L = K.one)
    (hx : O.le K.zero x) (hx1 : O.le x K.one) (hx99 : O.le K.one (K.mul (cN K 100) x)) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VPairInf.EL K x L xo) := by
  have hM : 30 ≤ L + 1 + xo := Nat.le_trans hL (Nat.le_trans (Nat.le_succ L) (Nat.le_add_right _ _))
  have hB := VPairInf.B_nn K O h1 x (L + 1 + xo) hx hx1 (three K O h1 h10 x hx hx99 _ hM)
  have hA : O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)) := by
    have ⟨r, hr⟩ := VQChunk.le_ex hL
    have e : L + 1 + xo = 30 + (r + 1 + xo) := by rw [hr]; lib_nat
    rw [e]
    exact A_nn1 K O h1 h10 x _ hx hx1 hx99
  exact E_gen K O F h1 h10 hdec harch x L xo hs (pos_x K O h1 h10 x hx hx99) hx1 hZ hA hB
    (fun n => VTzTail.br_nn K O h1 h10 _ (VRemI.z_nn K O x hx1) (VRemI.z_le K O x hx) (z99 K O x hx99) (L + 1) xo n (Nat.succ_le_succ hL))

end VTzPair

#print axioms VTzPair.pos_x
#print axioms VTzPair.three
#print axioms VTzPair.A_nn1
#print axioms VTzPair.E_ge1
#print axioms VTzPair.E_gen
#print axioms VTzPair.Ec_nn
