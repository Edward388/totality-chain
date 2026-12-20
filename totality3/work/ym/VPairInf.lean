/-
  ym/VPairInf — T45, W-pos, pair route for large L: the pair E(α_L, A_L(0), α_{L+1}, A_{L+1}(0)) is nonnegative for
  even L with a = L + 1 ≥ 31, M = a + xo, Z = 1 − x, 0 ≤ x, 100x ≤ 1 and 3 ≤ a·(a·x):
    A_nn, B_nn   the theta weights cA, cB are nonnegative                  (VPairA.A_core, VPairB.B_nn)
    E_ge         E ≥ −2·Z^(2N+1)·N·(N·(A + B·N²)) for N = L + 10a³ + k     (VPairT.E_T, VThetaN.theta_N, VTailM.tail_all_m)
    err_le       N = 5q  ⇒  the error times x⁵·q is at most 1250·(A + B)    ((Z^q·q·x)⁵ ≤ 1)
    E_nn         **0 ≤ E**, for an Archimedean ring in which equality with 0 is decided
  E does not depend on k, so the theta error is removed by letting k grow; no margin in the tail bracket is needed.
  Lean 4 core only, no axioms.
-/
import ym.VTailM
import ym.VPairT
import ym.VPairA
import ym.VThetaN
import ym.SpecGap
import ym.VQChunk

namespace VPairInf

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 3 ≤ m·(m·x) in the form (m·m)·x -/
theorem hv2 (m x : R) (hv : O.le (cN K 3) (K.mul m (K.mul m x))) : O.le (cN K 3) (K.mul (K.mul m m) x) := by
  have e : K.mul m (K.mul m x) = K.mul (K.mul m m) x := by lib_ring
  rw [e] at hv
  exact hv

set_option maxHeartbeats 0 in
/-- **cA ≥ 0** -/
theorem A_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (r : Nat) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (hv : O.le (cN K 3) (K.mul (cN K (30 + r)) (K.mul (cN K (30 + r)) x))) :
    O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (30 + r) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (30 + r) + 4)) (30 + r)) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have eM : cN K (30 + r) = K.add (cN K 30) (cN K r) := SU2Char.cN_add K 30 r
  have s := VPairB.one_sub_ge K O h1 (K.add K.one (K.neg x)) z0 z1 (2 * (30 + r) + 1)
  rw [← N0BandM.pwR_pw, VRemI.z_x K x, SU2Char.cN_add K (2 * (30 + r)) 1, SU2CharExp.cN_mul K 2 (30 + r), VRemI.c1, eM] at s
  have v := hv2 K O _ _ hv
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
    have d := O.mul_nonneg _ _ mm (VHPart.le_sub K O _ _ hx100)
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 18) mm) d)
      (B2Box.cN_nn K O h1 300)
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (K.add (cN K 30) (cN K r)) (K.add (cN K 30) (cN K r)) = m
    have e300 : cN K 300 = K.mul (cN K 100) (cN K 3) := SU2CharExp.cN_mul K 100 3
    have e19 : cN K 19 = K.add (cN K 18) K.one := by rw [← VRemI.c1]; exact SU2Char.cN_add K 18 1
    rw [e300, e19]
    generalize cN K 100 = c
    generalize cN K 18 = c'
    generalize cN K 3 = c3
    lib_ring

/-- **cB ≥ 0** -/
theorem B_nn (h1 : O.le K.zero K.one) (x : R) (M : Nat) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hv : O.le (cN K 3) (K.mul (cN K M) (K.mul (cN K M) x))) :
    O.le K.zero (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * M + 1)) (pwR K (K.add K.one (K.neg x)) (4 * M + 4))) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have v := hv2 K O _ _ hv
  rw [← SU2CharExp.cN_mul K M M] at v
  have hMn : M ≤ 2 * M + 1 := by
    rw [show 2 * M + 1 = M + (M + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have m := O.mul_le_mul_right _ _ x (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul hMn hMn)) hx
  have c23 := SU2CharExp.cN_mono K O h1 2 3 (by decide)
  rw [VRemI.c2] at c23
  have b := VPairB.B_nn K O h1 (K.add K.one (K.neg x)) z0 z1 (2 * M + 1) (by
    rw [VRemI.z_x K x]
    exact O.le_trans _ _ _ c23 (O.le_trans _ _ _ v m))
  rw [← N0BandM.pwR_pw] at b
  unfold VPairTheta2.cB
  rw [VRemI.v_eq K (K.add K.one (K.neg x)) M]
  exact b

/-- the theta error at N -/
def Er (Z A B : R) (N : Nat) : R :=
  K.mul (K.mul (K.add K.one K.one) (pwR K Z (2 * N + 1))) (K.mul (cN K N) (K.mul (cN K N) (K.add A (K.mul B (K.mul (cN K N) (cN K N))))))

/-- the pair at L, M = L + 1 + xo -/
def EL (x : R) (L xo : Nat) : R :=
  VPairDec.E K (VXL.alphaL K (K.add K.one (K.neg x)) L) (VXL.AL K (K.add K.one (K.neg x)) L 0)
    (VXL.alphaL K (K.add K.one (K.neg x)) (L + 1)) (VXL.AL K (K.add K.one (K.neg x)) (L + 1) 0)
    (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)

/-- 1 − x squared is not 1 -/
theorem zz_ne (h1 : O.le K.zero K.one) (x : R) (hx : Pos K O x) (hx1 : O.le x K.one) :
    K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)) ≠ K.one := by
  intro e
  have z0 := VRemI.z_nn K O x hx1
  have s := O.mul_nonneg _ _ hx.1 z0
  have t := O.add_le_add _ _ _ _ (O.le_refl x) s
  have e1 : K.add x (K.mul x (K.add K.one (K.neg x))) =
      K.add K.one (K.neg (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))) := by lib_ring
  have e2 : K.add x K.zero = x := by lib_ring
  have e3 : K.add K.one (K.neg K.one) = K.zero := by lib_ring
  rw [e1, e, e2, e3] at t
  exact hx.2 (O.le_antisymm _ _ t hx.1)

set_option maxHeartbeats 0 in
/-- **the pair is at least minus the theta error, for every k** -/
theorem E_ge (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (L xo p k : Nat) (hL : 30 ≤ L)
    (hp : VFarI.mF (L + 1) = 8 + p) (hs : AltSplit.sgn K L = K.one)
    (hx : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K (L + 1)) (K.mul (cN K (L + 1)) x))) (hZ : Pos K O (K.add K.one (K.neg x)))
    (hA : O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)))
    (hB : O.le K.zero (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)))) :
    O.le (K.neg (Er K (K.add K.one (K.neg x))
        (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo))
        (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))) (L + 1 + (7 + p + k)))) (EL K x L xo) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have px := (VTailC.pos_of_v K O h1 h10 _ _ (B2Box.cN_nn K O h1 (L + 1)) hx hv).2
  have th := VThetaN.theta_N K O F h1 h10 (K.add K.one (K.neg x)) hZ.2 z0 z1 (O.mul_nonneg _ _ z0 z0)
    (O.le_trans _ _ _ (VRemP.mul_le_r K O _ _ z1 z0) z1) (zz_ne K O h1 x px hx1) (L + 1 + (7 + p + k)) _ _ hA hB
  have t := VTailM.tail_all_m K O h1 h10 x (L + 1) xo k (Nat.succ_le_succ hL) hx hx1 hx100 hv hZ
  rw [hp, show 8 + p + k = 7 + p + k + 1 by lib_nat] at t
  unfold EL
  rw [VPairT.E_T K _ _ _ L (L + 1 + xo) (7 + p + k), hs, K.one_mul]
  have s := O.add_le_add _ _ _ _ th t
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) s
  unfold Er
  generalize K.mul (K.mul (K.add K.one K.one) (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + (7 + p + k)) + 1))) _ = e
  lib_ring

set_option maxHeartbeats 0 in
/-- **the error at N = 5q times x⁵·q is bounded** -/
theorem err_le (h1 : O.le K.zero K.one) (x A B : R) (q : Nat) (hq : 1 ≤ q) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hA : O.le K.zero A) (hB : O.le K.zero B) :
    O.le (K.mul (Er K (K.add K.one (K.neg x)) A B (q * 5)) (K.mul (pwR K x 5) (cN K q))) (K.mul (cN K 1250) (K.add A B)) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have q0 := B2Box.cN_nn K O h1 q
  have P0 := AreaLower.pw_nn K O _ z0 h1 q
  have x5 := AreaLower.pw_nn K O x hx h1 5
  have two0 : O.le K.zero (K.add K.one K.one) := HeatGoodL.add_nn K O _ _ h1 h1
  -- (Z^q·(q·x))⁵ ≤ 1
  have d := VFarHead.dec K O h1 x (K.mul (cN K q) x) hx hx1 q (O.le_refl _)
  have d5 := VFarHead.pw_prod K O h1 _ _ P0 (O.mul_nonneg _ _ q0 hx) d 5
  -- Z^(2N+1) ≤ (Z^q)^5
  have a1 := VFarHead.pw_anti K O h1 _ z0 z1 (q * 5) (q * 5 + 1)
  rw [show q * 5 + (q * 5 + 1) = 2 * (q * 5) + 1 by lib_nat, VFarHead.pw_mulexp K _ q 5] at a1
  -- the polynomial factor
  have N1 : O.le K.one (cN K (q * 5)) := by
    have t := SU2CharExp.cN_mono K O h1 1 (q * 5) (Nat.mul_le_mul hq (by decide : 1 ≤ 5))
    rw [VRemI.c1] at t
    exact t
  have N0 := O.le_trans _ _ _ h1 N1
  have NN1 : O.le K.one (K.mul (cN K (q * 5)) (cN K (q * 5))) := VPairA.one_le_mul K O h1 _ _ N1 N1
  have A1 : O.le A (K.mul A (K.mul (cN K (q * 5)) (cN K (q * 5)))) := by
    have t := PolyMono.mul_le_left K O A _ _ hA NN1
    have e : K.mul A K.one = A := by lib_ring
    rw [e] at t
    exact t
  have g1 := O.add_le_add _ _ _ _ A1 (O.le_refl (K.mul B (K.mul (cN K (q * 5)) (cN K (q * 5)))))
  have g2 := PolyMono.mul_le_left K O _ _ _ N0 (PolyMono.mul_le_left K O _ _ _ N0 g1)
  have g0 : O.le K.zero (K.mul (cN K (q * 5)) (K.mul (cN K (q * 5)) (K.add A (K.mul B (K.mul (cN K (q * 5)) (cN K (q * 5))))))) :=
    O.mul_nonneg _ _ N0 (O.mul_nonneg _ _ N0 (HeatGoodL.add_nn K O _ _ hA (O.mul_nonneg _ _ hB (O.mul_nonneg _ _ N0 N0))))
  have Z0 := AreaLower.pw_nn K O _ z0 h1 (2 * (q * 5) + 1)
  have m1 := PolyMono.mul_le_left K O _ _ _ two0 a1
  have m2 := VThetaN.mono_mul K O _ _ _ _ (O.mul_nonneg _ _ two0 Z0) m1 g0 g2
  have m3 := O.mul_le_mul_right _ _ (K.mul (pwR K x 5) (cN K q)) m2 (O.mul_nonneg _ _ x5 q0)
  have AB := HeatGoodL.add_nn K O _ _ hA hB
  have fin := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 1250) AB) d5
  unfold Er
  refine O.le_trans _ _ _ m3 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ fin (R2aAbs.leq K O _ _ ?_)))
  · rw [GKS2.pwR_mul K (cN K q) x 5, SU2CharExp.cN_mul K q 5]
    have e5 : pwR K (cN K q) 5 = K.mul (K.mul (K.mul (K.mul (K.mul K.one (cN K q)) (cN K q)) (cN K q)) (cN K q)) (cN K q) := rfl
    have c1250 : cN K 1250 = K.mul (K.add K.one K.one) (K.mul (cN K 5) (K.mul (cN K 5) (K.mul (cN K 5) (cN K 5)))) := by
      rw [← VRemI.c2, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
    rw [e5, c1250]
    generalize pwR K (pwR K (K.add K.one (K.neg x)) q) 5 = P
    generalize pwR K x 5 = y
    generalize cN K q = c
    generalize cN K 5 = f
    lib_ring
  · generalize K.mul (cN K 1250) (K.add A B) = c
    lib_ring

set_option maxHeartbeats 0 in
/-- **the pair is nonnegative** -/
theorem E_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (x : R) (L xo : Nat) (hL : 30 ≤ L) (hs : AltSplit.sgn K L = K.one)
    (hx : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K (L + 1)) (K.mul (cN K (L + 1)) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (EL K x L xo) := by
  have c0 := B2Box.cN_nn K O h1 (L + 1)
  have cm := SU2CharExp.cN_mono K O h1 (L + 1) (L + 1 + xo) (Nat.le_add_right _ _)
  have hvM : O.le (cN K 3) (K.mul (cN K (L + 1 + xo)) (K.mul (cN K (L + 1 + xo)) x)) :=
    O.le_trans _ _ _ hv (VThetaN.mono_mul K O _ _ _ _ c0 cm (O.mul_nonneg _ _ c0 hx) (O.mul_le_mul_right _ _ x cm hx))
  have hB := B_nn K O h1 x (L + 1 + xo) hx hx1 hvM
  have hA : O.le K.zero (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
      (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo)) := by
    have ⟨r, hr⟩ := VQChunk.le_ex hL
    have e : L + 1 + xo = 30 + (r + 1 + xo) := by rw [hr]; lib_nat
    rw [e] at hvM ⊢
    exact A_nn K O h1 h10 x _ hx hx1 hx100 hvM
  have ⟨p, hp⟩ := VTailIIa.mF_eq (L + 1) (Nat.succ_le_succ hL)
  have px := (VTailC.pos_of_v K O h1 h10 _ _ c0 hx hv).2
  cases O.le_total K.zero (EL K x L xo) with
  | inl h => exact h
  | inr h =>
    cases hdec (EL K x L xo) with
    | inl e => rw [e]; exact O.le_refl _
    | inr ne =>
      have nE : O.le K.zero (K.neg (EL K x L xo)) := by
        have t := VHPart.le_sub K O _ _ h
        rw [K.zero_add] at t
        exact t
      have x5 := AreaLower.pw_nn K O x hx h1 5
      have x5n := SpecGap.pw_ne K O h1 x hx px.2 5
      have dne : K.mul (pwR K x 5) (K.neg (EL K x L xo)) ≠ K.zero := by
        intro z
        have t := O.pos_mul_eq_zero _ _ x5 x5n z
        apply ne
        have e : EL K x L xo = K.neg (K.neg (EL K x L xo)) := by
          generalize EL K x L xo = y
          lib_ring
        rw [e, t]
        lib_ring
      have ⟨j, hj⟩ := harch _ (K.mul (cN K 1250) (K.add
        (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4)) (L + 1 + xo))
        (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (L + 1 + xo) + 1))
          (pwR K (K.add K.one (K.neg x)) (4 * (L + 1 + xo) + 4))))) (O.mul_nonneg _ _ x5 nE) dne
      refine absurd ?_ hj
      have g := E_ge K O F h1 h10 x L xo p (4 * (L + 1 + 7 + p) + 5 * j) hL hp hs hx hx1 hx100 hv hZ hA hB
      rw [show L + 1 + (7 + p + (4 * (L + 1 + 7 + p) + 5 * j)) = (L + 1 + 7 + p + j) * 5 by lib_nat] at g
      have b := err_le K O h1 x _ _ (L + 1 + 7 + p + j) (by
        rw [show L + 1 + 7 + p + j = 1 + (L + 7 + p + j) by lib_nat]
        exact Nat.le_add_right _ _) hx hx1 hA hB
      generalize Er K (K.add K.one (K.neg x)) _ _ ((L + 1 + 7 + p + j) * 5) = e at g b
      have jq := SU2CharExp.cN_mono K O h1 j (L + 1 + 7 + p + j) (Nat.le_add_left _ _)
      have q0 := B2Box.cN_nn K O h1 (L + 1 + 7 + p + j)
      generalize EL K x L xo = y at g nE ⊢
      have ny : O.le (K.neg y) e := by
        have t := VThetaErr.neg_le K O _ _ g
        have q : K.neg (K.neg e) = e := by lib_ring
        rw [q] at t
        exact t
      have s1 := O.mul_le_mul_right _ _ _ jq (O.mul_nonneg _ _ x5 nE)
      have s2 := O.mul_le_mul_right _ _ _ ny (O.mul_nonneg _ _ x5 q0)
      refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s2 b))
      generalize cN K (L + 1 + 7 + p + j) = c
      generalize pwR K x 5 = t
      lib_ring

end VPairInf

#print axioms VPairInf.hv2
#print axioms VPairInf.A_nn
#print axioms VPairInf.B_nn
#print axioms VPairInf.zz_ne
#print axioms VPairInf.E_ge
#print axioms VPairInf.err_le
#print axioms VPairInf.E_nn
