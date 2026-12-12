/-
  ym/R2a7Qb — T45, G56e-4b5 [T1] (R2a-7h): upper bounds of the end-term factor
      Q = 1000·(P_m·X₀ − 64·a_m·ρ²) + 1,   c = 2S,  P_m = c·m + m²,  a_m = c + 2m,  ρ = w·q^{2m}, w = 1 − u, q = 1 − x:
      vle      0 ≤ u ≤ 1, 0 ≤ x ≤ 1  ⇒  1 − w·q^{2m} ≤ u + 2m·x
      x0_eq    X₀(ρ, q) = 64v + 64v² + 10x,  v = 1 − ρ
      x0_le    0 ≤ v ≤ V  ⇒  X₀ ≤ 64V + 64V² + 10x;   x0_nn  0 ≤ v, 0 ≤ x  ⇒  0 ≤ X₀
      rho2     1 − 2v ≤ ρ²
      qsplit   Q = S·Qs + Q0,  Qs = 1000·(2m·X₀ − 128ρ²),  Q0 = 1000·(m²·X₀ − 128m·ρ²) + 1
      qs_le    3 ≤ m·u ≤ 3 + 2u, 0 ≤ X₀ ≤ X_b, om ≤ ρ²  ⇒  u·Qs ≤ 1000·(2(3 + 2u)·X_b − 128u·om)
      q0_le    same  ⇒  u²·Q0 ≤ 1000·((3 + 2u)²·X_b − 384u·om) + u²        (for either sign of om)
  Lean 4 core only, no axioms.
-/
import ym.R2a7EndB
import ym.ThetaLow
import ym.RingZ
import ym.CBLib
import ym.R2aT6
import ym.R2aAbs
import ym.HeatGoodL
import ym.PolyMono
import ym.N0Close
import ym.BDom

namespace R2a7Qb

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem vle (h1 : O.le K.zero K.one) (u x : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (m : Nat) :
    O.le (K.add K.one (K.neg (K.mul (K.add K.one (K.neg u)) (pwR K (K.add K.one (K.neg x)) (2 * m)))))
      (K.add u (K.mul (cN K (2 * m)) x)) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ hx0)
    exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))
  have b := ThetaLow.bern K O h1 (K.add K.one (K.neg x)) hq0 hq1 (2 * m)
  have hw : O.le K.zero (K.add K.one (K.neg u)) := BDom.subNN K O _ _ hu1
  have t := PolyMono.mul_le_left K O _ _ _ hw b
  -- (1 − u)·(1 − 2m·x) ≤ w·q^{2m}, and 1 − u − 2mx ≤ (1 − u)(1 − 2mx)
  have umx : O.le K.zero (K.mul u (K.mul (cN K (2 * m)) x)) :=
    O.mul_nonneg _ _ hu0 (O.mul_nonneg _ _ (BDom.cnn K O h1 _) hx0)
  have e1 : O.le (K.add K.one (K.neg (K.add u (K.mul (cN K (2 * m)) x))))
      (K.mul (K.add K.one (K.neg u)) (K.add K.one (K.neg (K.mul (cN K (2 * m)) (K.add K.one (K.neg (K.add K.one (K.neg x)))))))) := by
    have a := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg (K.add u (K.mul (cN K (2 * m)) x))))) umx
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
    · generalize cN K (2 * m) = M
      lib_ring
    · generalize cN K (2 * m) = M
      lib_ring
  have s2 := O.le_trans _ _ _ e1 t
  have s3 := R2aAbs.negle K O _ _ s2
  have s4 := O.add_le_add _ _ _ _ (O.le_refl K.one) s3
  exact O.le_trans _ _ _ s4 (N0Close.le_eq K O _ _ (by
    generalize cN K (2 * m) = M
    generalize pwR K (K.add K.one (K.neg x)) (2 * m) = P
    lib_ring))

theorem x0_eq (ρ x : R) :
    R2a7EndB.X0 K ρ (K.add K.one (K.neg x))
      = K.add (K.add (K.mul (cN K 64) (K.add K.one (K.neg ρ)))
          (K.mul (cN K 64) (K.mul (K.add K.one (K.neg ρ)) (K.add K.one (K.neg ρ))))) (K.mul (cN K 10) x) := by
  unfold R2a7EndB.X0 SU2Char.cN
  ring_z

theorem x0_le (h1 : O.le K.zero K.one) (ρ x V : R) (hv0 : O.le K.zero (K.add K.one (K.neg ρ)))
    (hvV : O.le (K.add K.one (K.neg ρ)) V) :
    O.le (R2a7EndB.X0 K ρ (K.add K.one (K.neg x)))
      (K.add (K.add (K.mul (cN K 64) V) (K.mul (cN K 64) (K.mul V V))) (K.mul (cN K 10) x)) := by
  rw [x0_eq K ρ x]
  have c64 := BDom.cnn K O h1 64
  have a := PolyMono.mul_le_left K O _ _ _ c64 hvV
  have vv := (R2aT6.pm K O _ _ _ _ hv0 hvV hv0 hvV).1
  have b := PolyMono.mul_le_left K O _ _ _ c64 vv
  exact O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ a b) (O.le_refl _)

theorem x0_nn (h1 : O.le K.zero K.one) (ρ x : R) (hv0 : O.le K.zero (K.add K.one (K.neg ρ))) (hx0 : O.le K.zero x) :
    O.le K.zero (R2a7EndB.X0 K ρ (K.add K.one (K.neg x))) := by
  rw [x0_eq K ρ x]
  have c64 := BDom.cnn K O h1 64
  exact HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ c64 hv0)
    (O.mul_nonneg _ _ c64 (O.mul_nonneg _ _ hv0 hv0))) (O.mul_nonneg _ _ (BDom.cnn K O h1 10) hx0)

theorem rho2 (ρ : R) : O.le (K.add K.one (K.neg (K.mul (cN K 2) (K.add K.one (K.neg ρ))))) (K.mul ρ ρ) := by
  have sq := CBLib.sq_nn K O (K.add K.one (K.neg ρ))
  have t := O.add_le_add _ _ _ _ sq (O.le_refl (K.add K.one (K.neg (K.mul (cN K 2) (K.add K.one (K.neg ρ))))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  unfold SU2Char.cN
  ring_z

/-- Qs = 1000·(2m·X₀ − 128ρ²) -/
def Qs (m X ρ : R) : R :=
  K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 2) m) X) (K.neg (K.mul (cN K 128) (K.mul ρ ρ))))

/-- Q0 = 1000·(m²·X₀ − 128m·ρ²) + 1 -/
def Q0 (m X ρ : R) : R :=
  K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul m m) X) (K.neg (K.mul (cN K 128) (K.mul m (K.mul ρ ρ)))))) K.one

theorem qsplit (S m X ρ : R) :
    K.add (K.mul (cN K 1000) (K.add (K.mul (K.add (K.mul (K.mul (cN K 2) S) m) (K.mul m m)) X)
        (K.neg (K.mul (K.mul (cN K 64) (K.add (K.mul (cN K 2) S) (K.mul (cN K 2) m))) (K.mul ρ ρ))))) K.one
      = K.add (K.mul S (Qs K m X ρ)) (Q0 K m X ρ) := by
  unfold Qs Q0 SU2Char.cN
  ring_z

theorem qs_le (h1 : O.le K.zero K.one) (u m X Xb ρ om : R) (hu0 : O.le K.zero u)
    (hm1 : O.le (K.mul m u) (K.add (cN K 3) (K.mul (cN K 2) u))) (hX0 : O.le K.zero X) (hXb : O.le X Xb)
    (hom : O.le om (K.mul ρ ρ)) :
    O.le (K.mul u (Qs K m X ρ))
      (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 2) (K.add (cN K 3) (K.mul (cN K 2) u))) Xb)
        (K.neg (K.mul (cN K 128) (K.mul u om))))) := by
  -- (m·u)·X ≤ (3 + 2u)·Xb
  have muX : O.le (K.mul (K.mul m u) X) (K.mul (K.add (cN K 3) (K.mul (cN K 2) u)) Xb) := by
    have a := O.mul_le_mul_right _ _ _ hm1 hX0
    have b3 : O.le K.zero (K.add (cN K 3) (K.mul (cN K 2) u)) :=
      HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 3) (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hu0)
    exact O.le_trans _ _ _ a (PolyMono.mul_le_left K O _ _ _ b3 hXb)
  -- u·om ≤ u·ρ²
  have uo := PolyMono.mul_le_left K O _ _ _ hu0 hom
  have a1 := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2) muX
  have a2 := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 128) uo)
  have s := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 1000) (O.add_le_add _ _ _ _ a1 a2)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold Qs
    generalize cN K 1000 = c1; generalize cN K 2 = c2; generalize cN K 128 = c3
    lib_ring
  · generalize cN K 1000 = c1; generalize cN K 2 = c2; generalize cN K 128 = c3; generalize cN K 3 = c4
    lib_ring

theorem q0_le (h1 : O.le K.zero K.one) (u m X Xb ρ om : R) (hu0 : O.le K.zero u) (hm0 : O.le (cN K 3) (K.mul m u))
    (hm1 : O.le (K.mul m u) (K.add (cN K 3) (K.mul (cN K 2) u))) (hX0 : O.le K.zero X) (hXb : O.le X Xb)
    (hom : O.le om (K.mul ρ ρ)) :
    O.le (K.mul (K.mul u u) (Q0 K m X ρ))
      (K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (K.add (cN K 3) (K.mul (cN K 2) u)) (K.add (cN K 3) (K.mul (cN K 2) u))) Xb)
        (K.neg (K.mul (cN K 384) (K.mul u om))))) (K.mul u u)) := by
  have b3 : O.le K.zero (K.add (cN K 3) (K.mul (cN K 2) u)) :=
    HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 3) (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hu0)
  have mu0 : O.le K.zero (K.mul m u) := O.le_trans _ _ _ (BDom.cnn K O h1 3) hm0
  -- (m u)²·X ≤ (3 + 2u)²·Xb
  have sq := (R2aT6.pm K O _ _ _ _ mu0 hm1 mu0 hm1).1
  have sqX := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ sq hX0)
    (PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ b3 b3) hXb)
  -- 3·u·om ≤ (m u)·u·ρ²  (either sign of om)
  have ρ2 := CBLib.sq_nn K O ρ
  have mo : O.le (K.mul (K.mul (cN K 3) u) om) (K.mul (K.mul (K.mul m u) u) (K.mul ρ ρ)) := by
    cases O.le_total K.zero om with
    | inl hp =>
      have a := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 3) hu0) hom
      have b := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ hm0 hu0) ρ2
      exact O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) b)
    | inr hn =>
      have a : O.le (K.mul (K.mul (cN K 3) u) om) K.zero := by
        have t := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 3) hu0) hn
        exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))
      exact O.le_trans _ _ _ a (O.mul_nonneg _ _ (O.mul_nonneg _ _ mu0 hu0) ρ2)
  have a1 := sqX
  have a2 := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 128) mo)
  have s := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 1000) (O.add_le_add _ _ _ _ a1 a2))
    (O.le_refl (K.mul u u))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold Q0
    generalize cN K 1000 = c1; generalize cN K 128 = c3; generalize cN K 3 = c4
    lib_ring
  · unfold SU2Char.cN
    ring_z

end R2a7Qb

#print axioms R2a7Qb.vle
#print axioms R2a7Qb.x0_eq
#print axioms R2a7Qb.x0_le
#print axioms R2a7Qb.x0_nn
#print axioms R2a7Qb.rho2
#print axioms R2a7Qb.qsplit
#print axioms R2a7Qb.qs_le
#print axioms R2a7Qb.q0_le
