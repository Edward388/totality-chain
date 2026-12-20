/-
  ym/VTailM — T45, W-pos, pair route: the pair tail bracket br = 2·Alt_m + bd is nonnegative for every truncation
  m = 10a³ + k (VTailIIa.br, a ≥ 31, 0 ≤ x, 100x ≤ 1, 3 ≤ a·(a·x)):
    tail_I_m    region I (50ax ≤ 9, 4·xo·x ≤ 1)                 (VTailI.tail_I with VFarM.far_gen)
    tail_II_m   10w ≤ 7                                          (VTailIIa.core, VTailII.marg_II with VFarM.far_II)
    tail_all_m  **br(10a³ + k) ≥ 0 for every k**                  (the covering of WTail.tail_cov)
  The bracket at all large m is what removes the theta error: E = Θ_N + br_N for every N and the error of Θ_N tends to 0.
  Lean 4 core only, no axioms.
-/
import ym.WAll
import ym.VFarM

namespace VTailM

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **far head plus Boole remainder stay below the margin, every m** -/
theorem err_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo k : Nat) (ha : 1 ≤ a) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9))
    (ht : O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one) :
    O.le (K.add (VFarI.hB K x a xo) (VRemI.rB K x a xo (VFarI.mF a + k))) (VTailC.S K (cN K a) (cN K xo) x) := by
  have ca := B2Box.cN_nn K O h1 a
  have cx := B2Box.cN_nn K O h1 xo
  have P := VTailC.pos_of_v K O h1 h10 _ _ ca hx hv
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
  have f := VFarI.far_I K O h1 h10 x a xo ha hx hx1 hu1 (VTailC.le_one_of K O h1 3 _ (O.mul_nonneg _ _ cx hx) ht) hv
  have r := VRemI.rem_I K O h1 h10 x a xo (VFarI.mF a + k) hx hx1 (B2Box.pos_mul K O _ _ P.1 P.2) hv hu ht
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
  unfold VRemQ.tR VTailC.S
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

set_option maxHeartbeats 0 in
/-- **region I** -/
theorem tail_I_m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo k : Nat) (ha : 1 ≤ a) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9))
    (ht : O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one)
    (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a + k)) := by
  have pv := VTailC.pos_of_v K O h1 h10 _ _ (B2Box.cN_nn K O h1 a) hx hv
  have hm := VL3FinM.gP_marg K O h1 h10 a xo x hx hx1 hv hu ht
  rw [VTailI.m0_eq] at hm
  have hS : O.le (VTailC.S K (cN K a) (cN K xo) x) (VH8Poly.gP K (K.add K.one (K.neg x)) a xo) := (VTailI.shrink K O _ _ _ _ (B2Box.cN_nn K O h1 a) (B2Box.cN_nn K O h1 xo) hx h1 (B2Box.pos_mul K O _ _ pv.1 pv.2)
      (VTailI.u_one K O h1 h10 _ hu)
      (VTailC.marg_cancel K O h1 94221041648618308590821396331094206288980785757303237915039062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 VL3MargI.hm0 VL3MargI.hm1 606044480126338793122377745339498957294688872601560398973265076382384816710332392508675525277794804424047470092773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
        (B2Box.pos_succ K O h1 h10 606044480126338793122377745339498957294688872601560398973265076382384816710332392508675525277794804424047470092773437499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) _ _ _ _
        (N0BandM.pwR_pw K (cN K a) 82 ▸ R2aPos.pw_pos K O h1 h10 _ pv.1 82) hm))
  exact VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a + k) _ _
    (O.le_trans _ _ _ (err_le K O h1 h10 x a xo k ha hx hx1 hx100 hv hu ht) hS)
    (VFarM.far_gen K O h1 h10 _ x hx hx1 a xo k ha hv (VRemI.dat K O h1 x hx hx1 (a + xo)))
    (VRemI.rem_abs K O h1 h10 x hx hx1 hx100 a xo (VFarI.mF a + k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **region II by w alone** -/
theorem tail_II_m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo k : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (w7 : O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a + k)) := by
  cases O.le_total (K.mul (cN K 5) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 2) with
  | inl h =>
    have ⟨n, hn⟩ := VTailIIa.mF_eq a ha
    rw [hn, show 8 + n + k = 8 + (n + k) by lib_nat]
    exact VTailIIa.core K O h1 h10 x a xo (n + k) ⟨ha, h, hx0, hx100, hx1⟩
  | inr h =>
    have H : VTailII.Reg K O x a := ⟨ha, WTailII.dbl K O _ h, w7, hx0, hx100, hx1⟩
    exact VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a + k) (VTailII.qq K a xo) (VTailII.rr K x a xo (VFarI.mF a + k))
      (VTailII.marg_II K O h1 h10 x a xo (VFarI.mF a + k) H)
      (VFarM.far_II K O h1 h10 x hx0 hx1 (VTailII.x2 K O h1 x hx0 hx100) a xo k ha hv w7)
      (VTailII.rem_II K O h1 h10 x a xo (VFarI.mF a + k) H)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **region I-b** -/
theorem tail_Ib_m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo k : Nat) (H : VTailIb.Reg K O x a xo)
    (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a + k)) :=
  VTailPos.tail_pos K O h1 h10 _ hZ a xo (VFarI.mF a + k) (VTailIb.qq K x a xo) (VTailIb.rr K x a xo (VFarI.mF a + k))
    (VTailIb.marg_Ib K O h1 h10 x a xo (VFarI.mF a + k) H)
    (VFarM.far_s K O h1 h10 x _ H.x0 H.xx (VTailIb.x2 K O h1 x H.x0 H.x1) a xo k (Nat.le_trans (by decide) H.a31) H.hv
      (VTailIb.as1 K O h1 h10 x a xo H))
    (VTailIb.rem_Ib K O h1 h10 x a xo (VFarI.mF a + k) H)

/-- **the pair tail bracket is nonnegative for every m = 10a³ + k** -/
theorem tail_all_m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo k : Nat) (ha : 31 ≤ a)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (VTailIIa.br K (K.add K.one (K.neg x)) a xo (VFarI.mF a + k)) := by
  cases O.le_total (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7) with
  | inl w7 => exact tail_II_m K O h1 h10 x a xo k ha hx0 hx1 hx100 hv w7 hZ
  | inr w7 =>
    cases O.le_total (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9) with
    | inr h9 => exact tail_II_m K O h1 h10 x a xo k ha hx0 hx1 hx100 hv (WCover.w_le K O h1 h10 x hx0 hx1 hx100 a h9) hZ
    | inl hu =>
      cases O.le_total (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one with
      | inl ht => exact tail_I_m K O h1 h10 x a xo k (Nat.le_trans (by decide) ha) hx0 hx1 hx100 hv hu ht hZ
      | inr ht => exact tail_Ib_m K O h1 h10 x a xo k ⟨ha, w7, hv, hu, ht, hx0, hx100, hx1⟩ hZ

end VTailM

#print axioms VTailM.err_le
#print axioms VTailM.tail_I_m
#print axioms VTailM.tail_II_m
#print axioms VTailM.tail_Ib_m
#print axioms VTailM.tail_all_m
