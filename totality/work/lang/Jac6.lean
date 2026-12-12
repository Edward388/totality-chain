/-
  lang/Jac6 — T48, cycle 731: **the class formula and T(1)² + 2T(g)² = 16p** (OPEN 256a-split): in 𝔽_p with i² = −1, s² = −i,
  g a non-square, N4(c) = #{y : y⁴ = c}:
    n4_zero, n4_four   N4(c) = 0 unless c is a 4th power, N4(e⁴) = 4
    cls_formula        c ≠ 0:  4T(c)² = T(1)²·N4(c) + 2T(g)²(1 − χ(c))
    T_zero             T(0) = 0
    jac_sum            T(1)² + 2T(g)² = 16p        (summing cls_formula against Jac3.jac_moment)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jac5

namespace Jac6

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem hm1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1 := by
  have hi0 : i ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by rw [← hi, e]; lib_ring)
  rw [show (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).mul i i by rw [show (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring, hi]; lib_ring]
  exact QChar.chi_sq m hpr i hi0

/-- N4(c) = 0 when c is not a 4th power (every y⁴ = c would make c a 4th power). -/
theorem n4_zero (c : Zp (2 * m + 1 + 1)) (h : ∀ y, ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) ≠ c) : (sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) c) (L m)) = 0 := by
  rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.zero) (fun y => Jac3.dz m _ _ (h y))]; exact zsum0 _

theorem n4_four (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (e : Zp (2 * m + 1 + 1)) (he : e ≠ (ring (2 * m + 1 + 1)).zero) : (sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e))) (L m)) = 4 := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  rw [sumK_ext LibInt.intR _ (fun y => LibInt.intR.add (LibInt.intR.add (LibInt.intR.add (delta LibInt.intR y e) (delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg e)))
      (delta LibInt.intR y ((ring (2 * m + 1 + 1)).mul i e))) (delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i e)))) (fun y => by
    rw [delta_symm, Jac3.four_delta m hpr h hh i s hi hs e y he]; rfl)]
  rw [sumK_add, sumK_add, sumK_add, hcomp, hcomp, hcomp, hcomp]; rfl

theorem cls_formula (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (g : Zp (2 * m + 1 + 1)) (hg : chi m g = -1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    4 * (Jac1.T m c * Jac1.T m c) = Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one * (sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) c) (L m)) + 2 * (Jac1.T m g * Jac1.T m g) * (1 + -chi m c) := by
  have m1 := hm1 m hpr i hi
  rcases Euler.euler_pm m hpr c hc with ep | en
  · have hc1 : chi m c = 1 := chi_one_of m c hc ep
    obtain ⟨d, hd⟩ := Jac5.sqrt_chi m hpr c hc1
    have hd0 : d ≠ (ring (2 * m + 1 + 1)).zero := fun d0 => hc (by rw [← hd, d0]; lib_ring)
    rw [hc1]
    rcases Euler.euler_pm m hpr d hd0 with dp | dn
    · obtain ⟨e, he⟩ := Jac5.sqrt_chi m hpr d (chi_one_of m d hd0 dp)
      have he0 : e ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => hd0 (by rw [← he, e0]; lib_ring)
      have hce : c = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e)) := by rw [← hd, ← he]
      rw [hce, Jac5.cls4 m hpr e he0, n4_four m hpr h hh i s hi hs e he0]; lib_int
    · have hdm : chi m d = -1 := chi_neg_of m d hd0 (by rw [dn]; exact ne_pm m)
      rw [← hd, Jac4.zero_cls m hpr d hdm]
      rw [n4_zero m _ (fun y ey => by
        rcases SqCount.sq_eq m hpr _ _ ey with e1 | e1
        · have : chi m d = 1 := by
            rw [← e1]
            have hy : y ≠ (ring (2 * m + 1 + 1)).zero := fun y0 => hd0 (by
              have : (ring (2 * m + 1 + 1)).mul d d = (ring (2 * m + 1 + 1)).zero := by rw [← ey, y0]; lib_ring
              rcases G4Gen.mul_eq_zero m hpr _ _ this with e2 | e2 <;> exact e2)
            exact QChar.chi_sq m hpr y hy
          rw [hdm] at this; exact Int.noConfusion this
        · have : chi m d = 1 := by
            have e2 : d = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul y y) := by
              rw [show d = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg d) by lib_ring, ← e1]; lib_ring
            have hy : y ≠ (ring (2 * m + 1 + 1)).zero := fun y0 => hd0 (by rw [e2, y0]; lib_ring)
            rw [e2, chi_mul m hpr, m1, QChar.chi_sq m hpr y hy]; rfl
          rw [hdm] at this; exact Int.noConfusion this)]
      lib_int
  · have hcm : chi m c = -1 := chi_neg_of m c hc (by rw [en]; exact ne_pm m)
    rw [hcm, Jac5.clsN m hpr c g hcm hg]
    rw [n4_zero m _ (fun y ey => by
      have hy : y ≠ (ring (2 * m + 1 + 1)).zero := fun y0 => hc (by rw [← ey, y0]; lib_ring)
      have hyy : (ring (2 * m + 1 + 1)).mul y y ≠ (ring (2 * m + 1 + 1)).zero := Jac5.nz_mul m hpr _ _ hy hy
      have := QChar.chi_sq m hpr _ hyy
      rw [ey, hcm] at this; exact Int.noConfusion this)]
    lib_int


theorem sum3 (f1 f2 f3 : Zp (2 * m + 1 + 1) → Int) (a b d : Int) :
    sumK LibInt.intR (fun c => a * f1 c + b * f2 c + d * f3 c) (L m)
      = a * sumK LibInt.intR f1 (L m) + b * sumK LibInt.intR f2 (L m) + d * sumK LibInt.intR f3 (L m) := by
  show sumK LibInt.intR (fun c => LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul a (f1 c)) (LibInt.intR.mul b (f2 c))) (LibInt.intR.mul d (f3 c))) (L m) = _
  rw [sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, ← mul_sumK]; rfl

theorem T_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : Jac1.T m (ring (2 * m + 1 + 1)).zero = 0 := by
  unfold Jac1.T
  rw [sumK_ext LibInt.intR _ (chi m) (fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).zero by lib_ring]
    · rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) x) x) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) x by lib_ring,
        Genus2.chi_sq_mul m hpr _ _ (Jac5.nz_mul m hpr _ _ hx hx)])]
  exact QChar.chi_sum m hpr

/-- **T(1)² + 2T(g)² = 16p.** -/
theorem jac_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (g : Zp (2 * m + 1 + 1)) (hg : chi m g = -1) :
    Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one + 2 * (Jac1.T m g * Jac1.T m g) = 16 * JacobMoment.P m := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  generalize hA : Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one = A
  generalize hB : Jac1.T m g * Jac1.T m g = B
  have pt : ∀ c, 4 * (Jac1.T m c * Jac1.T m c) = A * (sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) c) (L m)) + (2 * B) * (1 + -chi m c) + (-(A + 2 * B)) * delta LibInt.intR c (ring (2 * m + 1 + 1)).zero := fun c => by
    by_cases hc : c = (ring (2 * m + 1 + 1)).zero
    · rw [hc, T_zero m hpr, chi_zero, Jac3.dl m _ _ rfl]
      rw [sumK_ext LibInt.intR _ (fun y => delta LibInt.intR y (ring (2 * m + 1 + 1)).zero) (fun y => by
        by_cases hy : y = (ring (2 * m + 1 + 1)).zero
        · rw [hy, Jac3.dl m _ _ (by lib_ring), Jac3.dl m _ _ rfl]
        · rw [Jac3.dz m _ _ (Jac5.nz_mul m hpr _ _ (Jac5.nz_mul m hpr _ _ hy hy) (Jac5.nz_mul m hpr _ _ hy hy)), Jac3.dz m _ _ hy]), hcomp, Genus2.oneI]
      lib_int
    · rw [Jac6.cls_formula m hpr h hh i s hi hs g hg c hc, hA, hB, Jac3.dz m _ _ hc]; lib_int
  have hsum := congrArg (fun F => F) (sumK_ext LibInt.intR _ _ pt (L m))
  rw [sum3] at hsum
  -- Σ 4T² = 4ΣT²
  have h4 : sumK LibInt.intR (fun c => 4 * (Jac1.T m c * Jac1.T m c)) (L m) = 4 * sumK LibInt.intR (fun c => Jac1.T m c * Jac1.T m c) (L m) := by
    show _ = LibInt.intR.mul _ _
    rw [mul_sumK]; rfl
  rw [h4, Jac3.jac_moment m hpr h hh i s hi hs] at hsum
  have sN : sumK LibInt.intR (fun c => (sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) c) (L m))) (L m) = JacobMoment.P m := by
    rw [sumK_swap]
    rw [sumK_ext LibInt.intR _ (fun _ => (1 : Int)) (fun y => by
      rw [sumK_ext LibInt.intR _ (fun c => delta LibInt.intR c ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (fun c => delta_symm _ _ _), hcomp]; rfl)]
    exact QuadDiagonal.T1 m
  have sX : sumK LibInt.intR (fun c => 1 + -chi m c) (L m) = JacobMoment.P m := by
    rw [sumK_ext LibInt.intR _ (fun c => LibInt.intR.add 1 (LibInt.intR.mul (-1) (chi m c))) (fun c => by rw [Genus2.addI, Genus2.mulI]; lib_int),
      sumK_add, ← mul_sumK, QuadDiagonal.T1 m]
    have this : sumK LibInt.intR (chi m) (L m) = 0 := QChar.chi_sum m hpr
    show Int.ofNat (2 * m + 1 + 1 + 1) + -1 * sumK LibInt.intR (chi m) (L m) = _
    rw [this]; show Int.ofNat (2 * m + 1 + 1 + 1) + -1 * 0 = Int.ofNat (2 * m + 1 + 1 + 1); lib_int
  rw [sN, sX, hcomp, Genus2.oneI] at hsum
  -- (A + 2B)(p − 1) = 16 p (p − 1)
  have hP : JacobMoment.P m = Int.ofNat (2 * m + 1 + 1) + 1 := rfl
  rw [hP] at hsum ⊢
  apply JacobiNorm.int_cancel _ _ (2 * m + 1)
  generalize Int.ofNat (2 * m + 1 + 1) = Q at hsum ⊢
  rw [show (A + 2 * B) * Q = A * (Q + 1) + 2 * B * (Q + 1) + -(A + 2 * B) * 1 by lib_int, ← hsum]
  lib_int

end Jac6
#print axioms Jac6.hm1
#print axioms Jac6.n4_zero
#print axioms Jac6.n4_four
#print axioms Jac6.cls_formula
#print axioms Jac6.sum3
#print axioms Jac6.T_zero
#print axioms Jac6.jac_sum
