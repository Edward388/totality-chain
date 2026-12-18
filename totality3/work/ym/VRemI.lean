/-
  ym/VRemI — T45, W-pos, pair route, step e9a: the Boole-8 remainder of the pair tail on region I in the variables
  a, xo, x (Z = 1 − x, u = a·x, t = xo·x):
    sq_up     2·(1 − x)^n + 2nx ≤ 2 + (nx)²                        (second order Bernoulli)
    y_lo      50·a·x ≤ 9  ⇒  41·(a·x) ≤ 25·(1 − Z^{2a});   y_hi   1 − Z^{2a} ≤ 2·(a·x)
    rem_abs   |Alt_m(Δ⁸ G)| ≤ r  with  r = c₀R₀ + (c₁R₁ + c₂R₂)     (VPairRem.rem_P with the bounds of VRemP)
    rem_I     x²·r ≤ 248·u⁴x + 496·u⁴t                               (VRemQ.rem_le with VRemGeo.geo_d)
  for 0 < a·x, 50·a·x ≤ 9, 3 ≤ a·(a·x), 4·xo·x ≤ 1, 100·x ≤ 1.  Lean 4 core only, no axioms.
-/
import ym.VRemP
import ym.VRemQ
import ym.VPairBoole
import ym.BernSub
import ym.N0BandM

namespace VRemI

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem c1 : cN K 1 = K.one := by
  show K.add K.one K.zero = K.one
  lib_ring

theorem c2 : cN K 2 = K.add K.one K.one := by
  show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
  lib_ring

theorem z_nn (x : R) (hx1 : O.le x K.one) : O.le K.zero (K.add K.one (K.neg x)) := VHPart.le_sub K O _ _ hx1

theorem z_le (x : R) (hx : O.le K.zero x) : O.le (K.add K.one (K.neg x)) K.one := by
  apply VThetaLo.le_of_sub_nn K O
  have e : K.add K.one (K.neg (K.add K.one (K.neg x))) = x := by lib_ring
  rw [e]
  exact hx

theorem z_x (x : R) : K.add K.one (K.neg (K.add K.one (K.neg x))) = x := by lib_ring

/-- second order Bernoulli -/
theorem sq_up (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) : ∀ n : Nat,
    O.le (K.add (K.add (pwR K (K.add K.one (K.neg x)) n) (pwR K (K.add K.one (K.neg x)) n))
        (K.add (K.mul (cN K n) x) (K.mul (cN K n) x)))
      (K.add (K.add K.one K.one) (K.mul (K.mul (cN K n) x) (K.mul (cN K n) x)))
  | 0 => by
    show O.le (K.add (K.add K.one K.one) (K.add (K.mul K.zero x) (K.mul K.zero x)))
      (K.add (K.add K.one K.one) (K.mul (K.mul K.zero x) (K.mul K.zero x)))
    exact R2aAbs.leq K O _ _ (by lib_ring)
  | n + 1 => by
    have ih := O.mul_le_mul_right _ _ (K.add K.one (K.neg x)) (sq_up h1 x hx hx1 n) (z_nn K O x hx1)
    have cn := B2Box.cN_nn K O h1 n
    have p1 := O.mul_nonneg _ _ hx hx
    have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ cn hx) (O.mul_nonneg _ _ cn hx)) hx
    have p := O.add_le_add _ _ _ _ ih (HeatGoodL.add_nn K O _ _ p1 p2)
    rw [SU2Char.cN_add K n 1, c1]
    show O.le (K.add (K.add (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.add K.one (K.neg x)))
        (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.add K.one (K.neg x)))) _) _
    generalize pwR K (K.add K.one (K.neg x)) n = P at p ⊢
    generalize cN K n = c at p ⊢
    apply VThetaLo.le_of_sub_nn K O
    have q := VHPart.le_sub K O _ _ p
    have e : K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.mul (K.mul c x) (K.mul c x))) (K.add K.one (K.neg x)))
          (K.add (K.mul x x) (K.mul (K.mul (K.mul c x) (K.mul c x)) x)))
        (K.neg (K.add (K.mul (K.add (K.add P P) (K.add (K.mul c x) (K.mul c x))) (K.add K.one (K.neg x))) K.zero)) =
        K.add (K.add (K.add K.one K.one) (K.mul (K.mul (K.add c K.one) x) (K.mul (K.add c K.one) x)))
          (K.neg (K.add (K.add (K.mul P (K.add K.one (K.neg x))) (K.mul P (K.add K.one (K.neg x))))
            (K.add (K.mul (K.add c K.one) x) (K.mul (K.add c K.one) x)))) := by lib_ring
    rw [e] at q
    exact q

/-- u, t, y in terms of a, xo, x -/
theorem y_hi (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a : Nat) :
    O.le (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) (K.add (K.mul (cN K a) x) (K.mul (cN K a) x)) := by
  have b := BernSub.one_sub_pw K O _ (z_nn K O x hx1) (z_le K O x hx) (2 * a)
  rw [z_x K x, SU2CharExp.cN_mul K 2 a, c2] at b
  have e : K.mul (K.mul (K.add K.one K.one) (cN K a)) x = K.add (K.mul (cN K a) x) (K.mul (cN K a) x) := by
    generalize cN K a = c
    lib_ring
  rw [e] at b
  exact b

theorem y_lo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a : Nat)
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9)) :
    O.le (K.mul (cN K 41) (K.mul (cN K a) x)) (K.mul (cN K 25) (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a))))) := by
  have s := sq_up K O h1 x hx hx1 (2 * a)
  rw [SU2CharExp.cN_mul K 2 a, c2] at s
  have u0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 a) hx
  generalize pwR K (K.add K.one (K.neg x)) (2 * a) = P at s ⊢
  have e1 : K.mul (K.mul (K.add K.one K.one) (cN K a)) x = K.add (K.mul (cN K a) x) (K.mul (cN K a) x) := by
    generalize cN K a = c
    lib_ring
  rw [e1] at s
  generalize K.mul (cN K a) x = u at s u0 hu ⊢
  have q1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 25) (VHPart.le_sub K O _ _ s)
  have q2 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hu) u0
  have q := HeatGoodL.add_nn K O _ _ q1 (HeatGoodL.add_nn K O _ _ q2 q2)
  apply VThetaLo.le_of_sub_nn K O
  refine B2Box.nn_cancel K O (cN K 2) _ (B2Box.pos_succ K O h1 h10 1) ?_
  have e50 : cN K 50 = K.mul (cN K 2) (cN K 25) := SU2CharExp.cN_mul K 2 25
  have e41 : cN K 41 = K.add (K.mul (cN K 2) (cN K 25)) (K.neg (cN K 9)) := by
    have t : K.add (cN K 41) (cN K 9) = K.mul (cN K 2) (cN K 25) := by
      rw [← SU2Char.cN_add, ← SU2CharExp.cN_mul]
    rw [← t]
    generalize cN K 41 = m
    generalize cN K 9 = n
    lib_ring
  rw [e50] at q
  rw [e41]
  generalize cN K 25 = c at q ⊢
  generalize cN K 9 = n at q ⊢
  rw [c2] at q ⊢
  have e : K.add (K.mul c (K.add (K.add (K.add K.one K.one) (K.mul (K.add u u) (K.add u u)))
        (K.neg (K.add (K.add P P) (K.add (K.add u u) (K.add u u))))))
      (K.add (K.mul (K.add n (K.neg (K.mul (K.mul (K.add K.one K.one) c) u))) u)
        (K.mul (K.add n (K.neg (K.mul (K.mul (K.add K.one K.one) c) u))) u)) =
      K.mul (K.add K.one K.one) (K.add (K.mul c (K.add K.one (K.neg P)))
        (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) c) (K.neg n)) u))) := by lib_ring
  rw [e] at q
  exact q

/-- V = U²·Z² for U = Z^{2M+1}, V = Z^{4M+4} -/
theorem v_eq (Z : R) (M : Nat) : pwR K Z (4 * M + 4) = K.mul (K.mul (pwR K Z (2 * M + 1)) (pwR K Z (2 * M + 1))) (K.mul Z Z) := by
  have n : 4 * M + 4 = (2 * M + 1) + (2 * M + 1) + 2 := by lib_nat
  rw [n, GKS.pwR_add, GKS.pwR_add]
  show K.mul _ (K.mul (K.mul K.one Z) Z) = _
  rw [K.one_mul]

/-- the data U = Z^{2M+1}, d = (2M+1)·x -/
theorem dat (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    VRemP.Dat K O (pwR K (K.add K.one (K.neg x)) (2 * M + 1)) (K.add K.one (K.neg x)) (K.mul (cN K (2 * M + 1)) x) := by
  have z0 := z_nn K O x hx1
  have z1 := z_le K O x hx
  have b := BernSub.one_sub_pw K O _ z0 z1 (2 * M + 1)
  rw [z_x K x] at b
  exact ⟨AreaLower.pw_nn K O _ z0 h1 _, HeatClass.pw_le_one K O _ z0 z1 _, z0, z1, b⟩

/-- the three remainder sums -/
def R0 (x : R) (a m : Nat) : R :=
  QBinom.sumN K (fun i => K.mul (R2a7Rem.wt K (pwR K (K.add K.one (K.neg x)) (2 * a)) (K.add K.one (K.neg x)) i)
    (R2a7Coef0.Bd0 K (cN K i) (K.add (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) (K.mul (cN K (2 * i)) x)) x)) m
def R1 (x : R) (a m : Nat) : R :=
  QBinom.sumN K (fun i => K.mul (R2a7Rem.wt K (pwR K (K.add K.one (K.neg x)) (2 * a)) (K.add K.one (K.neg x)) i)
    (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) (K.mul (cN K (2 * i)) x)) x)) m
def R2 (x : R) (a m : Nat) : R :=
  QBinom.sumN K (fun i => K.mul (R2a7Rem.wt K (pwR K (K.add K.one (K.neg x)) (2 * a)) (K.add K.one (K.neg x)) i)
    (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * a)))) (K.mul (cN K (2 * i)) x)) x)) m

/-- the remainder bound -/
def rB (x : R) (a xo m : Nat) : R :=
  K.add (K.mul (VRemP.bP K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x)) a xo) (R0 K x a m))
    (K.add (K.mul (K.mul (K.mul (cN K 2) (cN K a)) (VRemP.bB K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x)))) (R1 K x a m))
      (K.mul (VRemP.bB K (K.mul (cN K (2 * (a + xo) + 1)) x) (K.add K.one (K.neg x))) (R2 K x a m)))

/-- **the Boole-8 remainder of the pair tail** -/
theorem rem_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one) (a xo m : Nat) :
    VRemP.Ab K O (rB K x a xo m) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) 8) m) := by
  have D := dat K O h1 x hx hx1 (a + xo)
  have z0 := z_nn K O x hx1
  have z1 := z_le K O x hx
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  rw [v_eq K (K.add K.one (K.neg x)) (a + xo)]
  exact VPairRem.rem_P K O h1 h10 _ _ _ _ _ _ _ _ _ _ _ m (VRemP.p0_abs K O h1 h10 _ _ _ D a xo)
    (VRemP.p1_abs K O h1 h10 _ _ _ D a) (VRemP.p2_abs K O _ _ _ D)
    (R2a7Rem0.rem0 K O h1 h10 _ x w0 w1 hx hx100 m) (R2a7Rem.rem1 K O h1 h10 _ x w0 w1 hx hx100 m)
    (R2a7Rem.rem2 K O h1 h10 _ x w0 w1 hx hx100 m)

/-- d = 2u + 2t + x -/
theorem d_eq (x : R) (a xo : Nat) : K.mul (cN K (2 * (a + xo) + 1)) x = VRemQ.dR K (K.mul (cN K a) x) x (K.mul (cN K xo) x) := by
  unfold VRemQ.dR
  rw [SU2Char.cN_add K (2 * (a + xo)) 1, SU2CharExp.cN_mul K 2 (a + xo), SU2Char.cN_add K a xo, c1]
  generalize cN K 2 = c
  generalize cN K a = p
  generalize cN K xo = q
  lib_ring

theorem b_eq (x d : R) : VRemP.bB K d (K.add K.one (K.neg x)) = K.add (K.mul d d) (K.add x x) := by
  unfold VRemP.bB
  rw [z_x K x]

/-- x²·c_d are the weights of VRemQ -/
theorem rB_eq (x : R) (a xo m : Nat) : K.mul (K.mul x x) (rB K x a xo m) =
    K.add (K.mul (VRemQ.g0 K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) (R0 K x a m))
      (K.add (K.mul (VRemQ.g1 K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) (R1 K x a m))
        (K.mul (VRemQ.g2 K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) (R2 K x a m))) := by
  unfold rB VRemP.bP VRemQ.g0 VRemQ.g1 VRemQ.g2 VRemQ.bR
  rw [b_eq, z_x K x, d_eq K x a xo, SU2Char.cN_add K a xo, c2]
  generalize VRemQ.dR K (K.mul (cN K a) x) x (K.mul (cN K xo) x) = d
  generalize R0 K x a m = r0
  generalize R1 K x a m = r1
  generalize R2 K x a m = r2
  generalize cN K a = p
  generalize cN K xo = q
  generalize cN K 4 = c
  lib_ring

/-- 3x ≤ u² from 3 ≤ a·(a·x) -/
theorem ux (x : R) (hx : O.le K.zero x) (a : Nat) (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) :
    O.le (K.mul (cN K 3) x) (K.mul (K.mul (cN K a) x) (K.mul (cN K a) x)) := by
  have t := O.mul_le_mul_right _ _ x hv hx
  have e : K.mul (K.mul (cN K a) (K.mul (cN K a) x)) x = K.mul (K.mul (cN K a) x) (K.mul (cN K a) x) := by
    generalize cN K a = p
    lib_ring
  rw [e] at t
  exact t

/-- 0 < 25y from 0 < 41u ≤ 25y -/
theorem pos_y (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u y : R) (hu : Pos K O u)
    (hl : O.le (K.mul (cN K 41) u) (K.mul (cN K 25) y)) : Pos K O y := by
  have p := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 40) hu
  refine ⟨B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 24) (O.le_trans _ _ _ p.1 hl), fun e => p.2 ?_⟩
  rw [e] at hl
  have z : K.mul (cN K 25) K.zero = K.zero := by
    generalize cN K 25 = c
    lib_ring
  rw [z] at hl
  exact O.le_antisymm _ _ hl p.1

/-- **the remainder on region I** -/
theorem rem_I (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo m : Nat) (hx : O.le K.zero x)
    (hx1 : O.le x K.one) (hu0 : Pos K O (K.mul (cN K a) x))
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (hu : O.le (K.mul (cN K 50) (K.mul (cN K a) x)) (cN K 9))
    (ht : O.le (K.mul (cN K 4) (K.mul (cN K xo) x)) K.one) :
    O.le (K.mul (K.mul x x) (rB K x a xo m)) (VRemQ.tR K (K.mul (cN K a) x) x (K.mul (cN K xo) x)) := by
  rw [rB_eq]
  have z0 := z_nn K O x hx1
  have z1 := z_le K O x hx
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  have lo := y_lo K O h1 h10 x hx hx1 a hu
  have a0 := VRemGeo.geo0 K O h1 _ x w0 w1 hx hx1 m
  have a1 := VRemGeo.geo1 K O h1 _ x w0 w1 hx hx1 m
  have a2 := VRemGeo.geo2 K O h1 _ x w0 w1 hx hx1 m
  rw [N0BandM.pwR_pw K _ 9] at a0
  rw [N0BandM.pwR_pw K _ 10] at a1
  rw [N0BandM.pwR_pw K _ 11] at a2
  exact VRemQ.rem_le K O h1 h10 _ x _ _ _ _ _ hu0 hx (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 xo) hx)
    (pos_y K O h1 h10 _ _ hu0 lo) hu (ux K O x hx a hv) ht lo (y_hi K O x hx hx1 a) a0 a1 a2

end VRemI

#print axioms VRemI.sq_up
#print axioms VRemI.y_lo
#print axioms VRemI.y_hi
#print axioms VRemI.v_eq
#print axioms VRemI.dat
#print axioms VRemI.rem_abs
#print axioms VRemI.rB_eq
#print axioms VRemI.rem_I
