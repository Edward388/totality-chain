/-
  ym/PeakTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15ec): **the sums of the peak functions with two values of κ**.
  ym/LinkSum bounds the grid sum of one link from above with κ₁ = 1/(4 (1 + θ)) and from below with κ₂ = (1 + θ)/4.  With H the sum over the points a h, a < m:
    two      **H for κ₁ is at most (1 + (κ₂ − κ₁) T)^k times H for κ₂, when (a h)² ≤ T for a < m**
    tail     j points more add at most j P(m h)
    big      **H is at least r (1 − k κ (r h)²)**, so it is large when h is small
    small    P(t) (1 + k κ t²) ≤ 1
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkSum
import ym.BasePlain

namespace PeakTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open BlockSum (sN)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (H sN_mo ad2 cn)
open LinkSum (P P_0 P_f fr fr_e fr_0)

/-- **two values of κ** -/
theorem two (κ1 κ2 T h : Q) (a1 : ratO.le ratR.zero κ1) (a2 : ratO.le κ1 κ2) (k m : Nat) (hT : ∀ a, a < m → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T) :
    ratO.le (H (P κ1 k) h m) (ratR.mul (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) k) (H (P κ2 k) h m)) := by
  have b0 := ratO.le_trans _ _ _ a1 a2
  unfold H
  rw [← GridCmp.sN_c]
  refine sN_mo _ _ m (fun a ha => ?_)
  have q := hT a ha
  generalize ratR.mul (cN ratR a) h = t at q ⊢
  have t0 := SphPos.sq0 t
  have d0 := to_sub ratR ratO _ _ a2
  have e := PeakFn.inv (PeakFn.dn κ2 t) (PeakFn.dn κ1 t) (fr κ2 t) (fr κ1 t) (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (fr_e κ2 t b0) (fr_e κ1 t a1) (fr_0 κ2 t b0) (fr_0 κ1 t a1) (by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ q)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0 (ratO.le_trans _ _ _ t0 q)) (ratO.mul_nonneg _ _ a1 t0))) ?_
    unfold PeakFn.dn
    lib_ring)
  have p := CkMono.pwm _ _ (fr_0 κ1 t a1) e k
  rw [LinkSum.pw_ml] at p
  exact p

/-- **the tail** -/
theorem tail (κ h : Q) (κ0 : ratO.le ratR.zero κ) (h0 : ratO.le ratR.zero h) (k m : Nat) : ∀ j, ratO.le (H (P κ k) h (m + j)) (ratR.add (H (P κ k) h m) (ratR.mul (cN ratR j) (P κ k (ratR.mul (cN ratR m) h))))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show H (P κ k) h m = ratR.add (H (P κ k) h m) (ratR.mul ratR.zero (P κ k (ratR.mul (cN ratR m) h)))
      generalize H (P κ k) h m = a
      generalize P κ k (ratR.mul (cN ratR m) h) = b
      lib_ring)
  | j + 1 => by
    have f := P_f κ k κ0 (ratR.mul (cN ratR m) h) (ratR.mul (cN ratR (m + j)) h) (ratO.mul_nonneg _ _ (cn m) h0) (by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn j) h0) ?_
      rw [SU2Char.cN_add]
      generalize cN ratR m = a
      generalize cN ratR j = b
      lib_ring)
    refine ratO.le_trans _ _ _ (ad2 (tail κ h κ0 h0 k m j) f) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add (H (P κ k) h m) (ratR.mul (ratR.add ratR.one (cN ratR j)) (P κ k (ratR.mul (cN ratR m) h)))
    generalize H (P κ k) h m = a
    generalize P κ k (ratR.mul (cN ratR m) h) = b
    generalize cN ratR j = c
    lib_ring

/-- the function near its peak -/
theorem near (κ t : Q) (κ0 : ratO.le ratR.zero κ) (k : Nat) (h1 : ratO.le (ratR.mul κ (ratR.mul t t)) ratR.one) : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR k) (ratR.mul κ (ratR.mul t t))))) (P κ k t) := by
  have u0 := ratO.mul_nonneg _ _ κ0 (SphPos.sq0 t)
  have e := fr_e κ t κ0
  have f0 := fr_0 κ t κ0
  refine ratO.le_trans _ _ _ (LinkBmp.bern _ h1 k) (CkMono.pwm _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h1) ?_) ?_ k)
  · generalize ratR.mul κ (ratR.mul t t) = u
    lib_ring
  · -- F − (1 − u) = F u² with F (1 + u) = 1
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ f0 (ratO.mul_nonneg _ _ u0 u0)) ?_
    unfold PeakFn.dn at e
    generalize ratR.mul κ (ratR.mul t t) = u at e ⊢
    generalize fr κ t = f at e ⊢
    refine Eq.trans (b := ratR.add f (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one u) f) (ratR.add ratR.one (ratR.neg u))))) (by rw [e, ratR.one_mul]) ?_
    lib_ring

/-- **the sum is large** -/
theorem big (κ h : Q) (κ0 : ratO.le ratR.zero κ) (h0 : ratO.le ratR.zero h) (k r : Nat) (h1 : ratO.le (ratR.mul κ (ratR.mul (ratR.mul (cN ratR r) h) (ratR.mul (cN ratR r) h))) ratR.one) :
    ratO.le (ratR.mul (cN ratR r) (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR k) (ratR.mul κ (ratR.mul (ratR.mul (cN ratR r) h) (ratR.mul (cN ratR r) h))))))) (H (P κ k) h r) := by
  have n := near κ (ratR.mul (cN ratR r) h) κ0 k h1
  have g : ∀ m, m ≤ r → ratO.le (ratR.mul (cN ratR m) (P κ k (ratR.mul (cN ratR r) h))) (H (P κ k) h m) := fun m => by
    induction m with
    | zero =>
      intro _
      refine R2aAbs.leq ratR ratO _ _ ?_
      show ratR.mul ratR.zero (P κ k (ratR.mul (cN ratR r) h)) = ratR.zero
      generalize P κ k (ratR.mul (cN ratR r) h) = a
      lib_ring
    | succ m ih =>
      intro l
      obtain ⟨d, e⟩ := BasePlain.le_ex _ _ (Nat.le_of_succ_le l)
      have f := P_f κ k κ0 (ratR.mul (cN ratR m) h) (ratR.mul (cN ratR r) h) (ratO.mul_nonneg _ _ (cn m) h0) (by
        refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn d) h0) ?_
        rw [e, SU2Char.cN_add]
        generalize cN ratR m = a
        generalize cN ratR d = b
        lib_ring)
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ad2 (ih (Nat.le_of_succ_le l)) f)
      show ratR.mul (ratR.add ratR.one (cN ratR m)) (P κ k (ratR.mul (cN ratR r) h)) = _
      generalize P κ k (ratR.mul (cN ratR r) h) = a
      generalize cN ratR m = b
      lib_ring
  exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (cn r) n) (g r (Nat.le_refl r))

/-- **the function far from its peak** -/
theorem small (κ t : Q) (κ0 : ratO.le ratR.zero κ) : ∀ k, ratO.le (ratR.mul (P κ k t) (ratR.add ratR.one (ratR.mul (cN ratR k) (ratR.mul κ (ratR.mul t t))))) ratR.one
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.one (ratR.add ratR.one (ratR.mul ratR.zero (ratR.mul κ (ratR.mul t t)))) = ratR.one
      generalize ratR.mul κ (ratR.mul t t) = u
      lib_ring)
  | k + 1 => by
    have ih := small κ t κ0 k
    have u0 := ratO.mul_nonneg _ _ κ0 (SphPos.sq0 t)
    have e := fr_e κ t κ0
    have f0 := fr_0 κ t κ0
    have p0 := P_0 κ k κ0 t
    show ratO.le (ratR.mul (ratR.mul (P κ k t) (fr κ t)) (ratR.add ratR.one (ratR.mul (ratR.add ratR.one (cN ratR k)) (ratR.mul κ (ratR.mul t t))))) ratR.one
    unfold PeakFn.dn at e
    generalize ratR.mul κ (ratR.mul t t) = u at ih u0 e ⊢
    generalize fr κ t = f at e f0 ⊢
    generalize P κ k t = p at ih p0 ⊢
    have c0 := cn k
    generalize cN ratR k = n at ih c0 ⊢
    -- p f (1 + (1 + n) u) ≤ p f (1 + u)(1 + n u) = p (1 + n u) ≤ 1
    refine ratO.le_trans _ (ratR.mul (ratR.mul p (ratR.mul (ratR.add ratR.one u) f)) (ratR.add ratR.one (ratR.mul n u))) _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 f0) (ratO.mul_nonneg _ _ c0 (ratO.mul_nonneg _ _ u0 u0))) (by lib_ring)) ?_
    rw [e, ratR.mul_comm p ratR.one, ratR.one_mul]
    exact ih

end PeakTwo
#print axioms PeakTwo.two
#print axioms PeakTwo.tail
#print axioms PeakTwo.near
#print axioms PeakTwo.big
#print axioms PeakTwo.small
