/-
  ym/VFarI — T45, W-pos, pair route, step e9b: the far head of the pair tail on region I at m = 10·a³ in the variables
  a, xo, x (Z = 1 − x, w = Z^{2a}, u = a·x, t = xo·x):
    far_abs   |hsum(G; m)| ≤ hB                                 (VFarHead.hs_abs, gq_abs with the bounds of VRemP)
    far_I     x²·hB ≤ 4·u⁴x                                      (VFarHead.dec_w: w^m·(6a²)^10 ≤ 1)
  Together with VRemI.rem_I (248·u⁴x + 496·u⁴t) this stays below the margin 256·u⁴x + 512·u⁴t of ym/VL3MargI.
  Lean 4 core only, no axioms.
-/
import ym.VFarHead
import ym.VRemI
import ym.R2aPos

namespace VFarI

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## bounds by natural numbers -/

/-- 0 ≤ a ≤ n -/
def In (n : Nat) (a : R) : Prop := O.le K.zero a ∧ O.le a (cN K n)

theorem in_mul (h1 : O.le K.zero K.one) (n m : Nat) (a b : R) (ha : In K O n a) (hb : In K O m b) : In K O (n * m) (K.mul a b) := by
  refine ⟨O.mul_nonneg _ _ ha.1 hb.1, ?_⟩
  rw [SU2CharExp.cN_mul]
  exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ b ha.2 hb.1) (PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 n) hb.2)

theorem in_add (n m : Nat) (a b : R) (ha : In K O n a) (hb : In K O m b) : In K O (n + m) (K.add a b) := by
  refine ⟨HeatGoodL.add_nn K O _ _ ha.1 hb.1, ?_⟩
  rw [SU2Char.cN_add]
  exact O.add_le_add _ _ _ _ ha.2 hb.2

theorem in_cN (h1 : O.le K.zero K.one) (n : Nat) : In K O n (cN K n) := ⟨B2Box.cN_nn K O h1 n, O.le_refl _⟩

theorem in_one (a : R) (h0 : O.le K.zero a) (h : O.le a K.one) : In K O 1 a := ⟨h0, by rw [VRemI.c1]; exact h⟩

/-- x²·c₀ + x²·c₁·E + x²·c₂·E² is bounded by 139 + (54·e + 27·e²) for u, t, x ≤ 1 and E = e -/
theorem in_g (h1 : O.le K.zero K.one) (u x t : R) (hu : In K O 1 u) (hx : In K O 1 x) (ht : In K O 1 t) (e : Nat) :
    In K O (139 + (54 * e + 27 * (e * e))) (K.add (VRemQ.g0 K u x t) (K.add (K.mul (VRemQ.g1 K u x t) (cN K e))
      (K.mul (VRemQ.g2 K u x t) (K.mul (cN K e) (cN K e))))) := by
  have c2 := in_cN K O h1 2
  have c4 := in_cN K O h1 4
  have ce := in_cN K O h1 e
  have xx := in_add K O _ _ _ _ hx hx
  have d : In K O 5 (VRemQ.dR K u x t) := in_add K O _ _ _ _ (in_add K O _ _ _ _ (in_mul K O h1 _ _ _ _ c2 hu) (in_mul K O h1 _ _ _ _ c2 ht)) hx
  have b : In K O 27 (VRemQ.bR K u x t) := in_add K O _ _ _ _ (in_mul K O h1 _ _ _ _ d d) xx
  have g0 : In K O 139 (VRemQ.g0 K u x t) := in_add K O _ _ _ _
    (in_mul K O h1 _ _ _ _ (in_add K O _ _ _ _ (in_mul K O h1 _ _ _ _ ht ht) (in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ c2 hu) ht)) b)
    (in_add K O _ _ _ _ (in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ c4 (in_add K O _ _ _ _ hu ht)) hx)
      (in_add K O _ _ _ _ d xx)) (in_mul K O h1 _ _ _ _ c2 (in_mul K O h1 _ _ _ _ hx hx)))
  have g1 : In K O 54 (VRemQ.g1 K u x t) := in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ c2 hu) hx) b
  have g2 : In K O 27 (VRemQ.g2 K u x t) := in_mul K O h1 _ _ _ _ (in_mul K O h1 _ _ _ _ hx hx) b
  exact in_add K O _ _ _ _ g0 (in_add K O _ _ _ _ (in_mul K O h1 _ _ _ _ g1 ce) (in_mul K O h1 _ _ _ _ g2 (in_mul K O h1 _ _ _ _ ce ce)))

/-- 139 + 54e + 27e² ≤ 220·(17c)² for e = 10c + 7, c ≥ 1 -/
theorem nat_e (c : Nat) (hc : 1 ≤ c) :
    139 + (54 * (c * 10 + 7) + 27 * ((c * 10 + 7) * (c * 10 + 7))) ≤ 220 * ((c * 17) * (c * 17)) := by
  have h7 : c * 10 + 7 ≤ c * 17 := by
    have t : 1 * 7 ≤ c * 7 := Nat.mul_le_mul_right 7 hc
    have s := Nat.add_le_add_left t (c * 10)
    have e : c * 10 + c * 7 = c * 17 := (Nat.left_distrib c 10 7).symm
    rw [e] at s
    exact s
  have h1 : 1 ≤ c * 17 := Nat.le_trans hc (by
    have t : c * 1 ≤ c * 17 := Nat.mul_le_mul_left c (by decide)
    rw [Nat.mul_one] at t
    exact t)
  generalize c * 10 + 7 = e at h7 ⊢
  generalize c * 17 = f at h7 h1 ⊢
  have ff : f ≤ f * f := by
    have t : f * 1 ≤ f * f := Nat.mul_le_mul_left f h1
    rw [Nat.mul_one] at t
    exact t
  have a1 : 139 * 1 ≤ 139 * (f * f) := Nat.mul_le_mul_left 139 (Nat.le_trans h1 ff)
  have a2 : 54 * e ≤ 54 * (f * f) := Nat.mul_le_mul_left 54 (Nat.le_trans h7 ff)
  have a3 : 27 * (e * e) ≤ 27 * (f * f) := Nat.mul_le_mul_left 27 (Nat.mul_le_mul h7 h7)
  have s := Nat.add_le_add a1 (Nat.add_le_add a2 a3)
  generalize f * f = g at s ⊢
  have eg : 139 * g + (54 * g + 27 * g) = 220 * g := by lib_nat
  rw [eg] at s
  exact s

/-! ## the far head -/

/-- m = 10·a³ -/
def mF (a : Nat) : Nat := a * a * a * 10

/-- the coefficient c₀ + (c₁E + c₂E²), E = m + 7 -/
def cF (x : R) (a xo : Nat) : R :=
  K.add (VRemP.bP K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x)) a xo)
    (K.add (K.mul (K.mul (K.mul (cN K 2) (cN K a)) (VRemP.bB K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x)))) (cN K (mF a + 7)))
      (K.mul (VRemP.bB K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x))) (K.mul (cN K (mF a + 7)) (cN K (mF a + 7)))))

/-- the bound of the far head -/
def hB (x : R) (a xo : Nat) : R :=
  K.mul (cN K 1024) (K.mul (cF K x a xo) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (mF a)))

theorem cF_eq (x : R) (a xo : Nat) : K.mul (K.mul x x) (cF K x a xo) =
    K.add (VRemQ.g0 K (K.mul (cN K a) x) x (K.mul (cN K xo) x))
      (K.add (K.mul (VRemQ.g1 K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) (cN K (mF a + 7)))
        (K.mul (VRemQ.g2 K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) (K.mul (cN K (mF a + 7)) (cN K (mF a + 7))))) := by
  unfold cF VRemP.bP VRemQ.g0 VRemQ.g1 VRemQ.g2 VRemQ.bR
  rw [VRemI.b_eq, VRemI.z_x K x, VRemI.d_eq K x a xo, SU2Char.cN_add K a xo, VRemI.c2]
  generalize VRemQ.dR K (K.mul (cN K a) x) x (K.mul (cN K xo) x) = d
  generalize cN K (mF a + 7) = E
  generalize cN K a = p
  generalize cN K xo = q
  generalize cN K 4 = c
  lib_ring

/-- **|hsum(G; 10a³)| ≤ hB** -/
theorem far_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a xo : Nat) :
    VRemP.Ab K O (hB K x a xo) (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (mF a)) := by
  have D := VRemI.dat K O h1 x hx hx1 (a + xo)
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  rw [VRemI.v_eq K (K.add K.one (K.neg x)) (a + xo)]
  have p0 := VRemP.p0_abs K O h1 h10 _ _ _ D a xo
  have p1 := VRemP.p1_abs K O h1 h10 _ _ _ D a
  have p2 := VRemP.p2_abs K O _ _ _ D
  have nn : ∀ b X : R, VRemP.Ab K O b X → O.le K.zero b := fun b X h => by
    have s := O.le_trans _ _ _ h.1 h.2
    have t := VHPart.le_sub K O _ _ s
    have e : K.add b (K.neg (K.neg b)) = K.mul (cN K 2) b := by
      rw [VRemI.c2]
      lib_ring
    rw [e] at t
    exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 1) t
  -- the eight terms have indices m + r with r ≤ 7
  have term : ∀ r, r ≤ 7 → VRemP.Ab K O (K.mul (cF K x a xo) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (mF a))) _ := fun r hr =>
    VFarHead.gq_abs K O h1 _ _ _ _ _ _ _ _ w0 w1 z0 z1 (nn _ _ p0) (nn _ _ p1) (nn _ _ p2) p0 p1 p2 (mF a) r 7 hr
  exact VFarHead.hs_abs8 K O h1 _ (mF a) _ (term 0 (by decide)) (term 1 (by decide)) (term 2 (by decide)) (term 3 (by decide))
    (term 4 (by decide)) (term 5 (by decide)) (term 6 (by decide)) (term 7 (by decide))

/-- L·A⁶·W ≤ 4·A⁴x⁵ in the form used below: W·(6A²)^10 ≤ 1, 3 ≤ A(Ax), 1 ≤ A -/
theorem small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A x W : R) (hA : O.le K.one A) (hx : O.le K.zero x)
    (hW : O.le (K.mul W (pwR K (K.mul (cN K 6) (K.mul A A)) 10)) K.one)
    (hv : O.le (cN K 3) (K.mul A (K.mul A x))) :
    O.le (K.mul (cN K 65105920) (K.mul (pwR K A 6) W)) (K.mul (cN K 4) (K.mul (pwR K A 4) (pwR K x 5))) := by
  have A0 := O.le_trans _ _ _ h1 hA
  have Ap : Pos K O A := ⟨A0, fun e => by
    rw [e] at hA
    exact h10 (O.le_antisymm _ _ hA h1)⟩
  have p6 := B2Box.pos_succ K O h1 h10 5
  have C := R2aPos.pw_pos K O h1 h10 _ (B2Box.pos_mul K O _ _ p6 (B2Box.pos_mul K O _ _ Ap Ap)) 10
  have a6 := AreaLower.pw_nn K O A A0 h1 6
  -- left side times C
  have l := PolyMono.mul_le_left K O (K.mul (cN K 65105920) (pwR K A 6)) _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) a6) hW
  -- right side: (A(Ax))^5 ≥ 3^5, A^14 ≥ A^6
  have v5 := VFarHead.pwR_le K O h1 _ _ (B2Box.cN_nn K O h1 3) hv 5
  have a14 : O.le (pwR K A 6) (pwR K A 14) := by
    have t := PolyMono.mul_le_left K O (pwR K A 6) _ _ a6 (VFarHead.one_le_pwR K O h1 A hA 8)
    have e1 : K.mul (pwR K A 6) K.one = pwR K A 6 := by
      generalize pwR K A 6 = p
      lib_ring
    rw [e1, ← GKS.pwR_add K A 6 8] at t
    exact t
  have r1 := O.mul_le_mul_right _ _ _ a14 (AreaLower.pw_nn K O _ (B2Box.cN_nn K O h1 3) h1 5)
  have r2 := PolyMono.mul_le_left K O (pwR K A 14) _ _ (AreaLower.pw_nn K O A A0 h1 14) v5
  have r := PolyMono.mul_le_left K O (K.mul (cN K 4) (pwR K (cN K 6) 10)) _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (AreaLower.pw_nn K O _ p6.1 h1 10)) (O.le_trans _ _ _ r1 r2)
  -- constants: 65105920 ≤ 4·6^10·3^5
  have k : O.le (cN K 65105920) (K.mul (K.mul (cN K 4) (pwR K (cN K 6) 10)) (pwR K (cN K 3) 5)) := by
    rw [N0BandM.pwR_pw K (cN K 6) 10, N0BandM.pwR_pw K (cN K 3) 5, VRemMaj.pw_cN K 6 10, VRemMaj.pw_cN K 3 5,
      ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
    exact SU2CharExp.cN_mono K O h1 _ _ (by decide)
  have k' := O.mul_le_mul_right _ _ _ k a6
  apply O.pos_cancel _ _ _ C.1 C.2
  have e1 : K.mul (K.mul (cN K 65105920) (K.mul (pwR K A 6) W)) (pwR K (K.mul (cN K 6) (K.mul A A)) 10) =
      K.mul (K.mul (cN K 65105920) (pwR K A 6)) (K.mul W (pwR K (K.mul (cN K 6) (K.mul A A)) 10)) := by
    generalize pwR K (K.mul (cN K 6) (K.mul A A)) 10 = c
    generalize pwR K A 6 = p
    generalize cN K 65105920 = n
    lib_ring
  have e2 : K.mul (K.mul (cN K 4) (K.mul (pwR K A 4) (pwR K x 5))) (pwR K (K.mul (cN K 6) (K.mul A A)) 10) =
      K.mul (K.mul (cN K 4) (pwR K (cN K 6) 10)) (K.mul (pwR K A 14) (pwR K (K.mul A (K.mul A x)) 5)) := by
    rw [GKS2.pwR_mul K (cN K 6) (K.mul A A) 10, GKS2.pwR_mul K A A 10, GKS2.pwR_mul K A (K.mul A x) 5, GKS2.pwR_mul K A x 5]
    have f1 : pwR K A 14 = K.mul (pwR K A 4) (pwR K A 10) := GKS.pwR_add K A 4 10
    have f2 : pwR K A 10 = K.mul (pwR K A 5) (pwR K A 5) := GKS.pwR_add K A 5 5
    rw [f1, f2]
    generalize pwR K A 4 = p
    generalize pwR K A 5 = q
    generalize pwR K x 5 = y
    generalize pwR K (cN K 6) 10 = s
    generalize cN K 4 = c
    lib_ring
  have e3 : K.mul (K.mul (cN K 65105920) (pwR K A 6)) K.one = K.mul (cN K 65105920) (pwR K A 6) := by
    generalize K.mul (cN K 65105920) (pwR K A 6) = p
    lib_ring
  have e4 : K.mul (K.mul (cN K 4) (pwR K (cN K 6) 10)) (K.mul (pwR K A 6) (pwR K (cN K 3) 5)) =
      K.mul (K.mul (K.mul (cN K 4) (pwR K (cN K 6) 10)) (pwR K (cN K 3) 5)) (pwR K A 6) := by
    generalize K.mul (cN K 4) (pwR K (cN K 6) 10) = c
    generalize pwR K A 6 = p
    generalize pwR K (cN K 3) 5 = s
    lib_ring
  rw [e1, e2]
  rw [e3] at l
  rw [e4] at r
  exact O.le_trans _ _ _ l (O.le_trans _ _ _ k' r)

/-- **x²·hB ≤ 4·u⁴·x** -/
theorem far_I (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (ha : 1 ≤ a) (hx : O.le K.zero x)
    (hx1 : O.le x K.one) (hu1 : O.le (K.mul (cN K a) x) K.one) (ht1 : O.le (K.mul (cN K xo) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) :
    O.le (K.mul (K.mul x x) (hB K x a xo)) (K.mul (cN K 4) (K.mul (pwR K (K.mul (cN K a) x) 4) x)) := by
  have iu := in_one K O _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 a) hx) hu1
  have it := in_one K O _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 xo) hx) ht1
  have g := in_g K O h1 _ x _ iu (in_one K O x hx hx1) it (mF a + 7)
  rw [← cF_eq] at g
  have c1 : 1 ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul ha ha) ha
  have g2 := O.le_trans _ _ _ g.2 (SU2CharExp.cN_mono K O h1 _ _ (nat_e (a * a * a) c1))
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (mF a)
  have dw := VFarHead.dec_w K O h1 x hx hx1 a 10 hv
  have A1 : O.le K.one (cN K a) := by
    have t := SU2CharExp.cN_mono K O h1 1 a ha
    rw [VRemI.c1] at t
    exact t
  have s := small K O h1 h10 (cN K a) x _ A1 hx dw hv
  have m1 := PolyMono.mul_le_left K O (cN K 1024) _ _ (B2Box.cN_nn K O h1 1024) (O.mul_le_mul_right _ _ _ g2 W0)
  unfold hB
  change O.le (K.mul (cN K 65105920) (K.mul (pwR K (cN K a) 6) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (mF a)))) _ at s
  generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (mF a) = W at m1 s ⊢
  generalize cF K x a xo = c at m1 ⊢
  have e1 : K.mul (cN K 1024) (K.mul (K.mul (K.mul x x) c) W) = K.mul (K.mul x x) (K.mul (cN K 1024) (K.mul c W)) := by
    generalize cN K 1024 = n
    lib_ring
  have e2 : K.mul (cN K 1024) (K.mul (cN K (220 * ((a * a * a * 17) * (a * a * a * 17)))) W) =
      K.mul (cN K 65105920) (K.mul (pwR K (cN K a) 6) W) := by
    have n : cN K 65105920 = K.mul (cN K 1024) (K.mul (cN K 220) (K.mul (cN K 17) (cN K 17))) := by
      rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
    rw [n, SU2CharExp.cN_mul K 220, SU2CharExp.cN_mul K (a * a * a * 17), SU2CharExp.cN_mul K (a * a * a) 17, SU2CharExp.cN_mul K (a * a) a,
      SU2CharExp.cN_mul K a a]
    show _ = K.mul _ (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (cN K a)) (cN K a)) (cN K a)) (cN K a)) (cN K a)) (cN K a)) W)
    generalize cN K a = p
    generalize cN K 1024 = n1
    generalize cN K 220 = n2
    generalize cN K 17 = n3
    lib_ring
  have e3 : K.mul (cN K 4) (K.mul (pwR K (cN K a) 4) (pwR K x 5)) = K.mul (cN K 4) (K.mul (pwR K (K.mul (cN K a) x) 4) x) := by
    rw [GKS2.pwR_mul K (cN K a) x 4]
    show K.mul _ (K.mul _ (K.mul (pwR K x 4) x)) = _
    generalize pwR K (cN K a) 4 = p
    generalize pwR K x 4 = q
    generalize cN K 4 = n
    lib_ring
  rw [e1, e2] at m1
  rw [e3] at s
  exact O.le_trans _ _ _ m1 s

end VFarI

#print axioms VFarI.in_g
#print axioms VFarI.nat_e
#print axioms VFarI.cF_eq
#print axioms VFarI.far_abs
#print axioms VFarI.small
#print axioms VFarI.far_I
