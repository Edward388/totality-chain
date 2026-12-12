/-
  lang/Sign2 — T48, cycle 736: **T(1) ≡ p − 5 (mod 16)** for T(1) = Σχ(x⁵ + x), when i² = −1, s² = −i in 𝔽_p (sign of 256a):
    fix_iv      [1/t = t] = [t = 0] + [t = 1] + [t = −1]
    inv_split   H(1/t) = H(t) ⇒ Σ H = 2·Σ_t H(t)[t < 1/t] + H(0) + H(1) + H(−1)      (LegendreFour.split3, swap_half)
    T1_H        T(1) = Σ_t χ(t + 1)R(t)
    t1_mod      T(1) = p − 5 + 16K
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Sign1
import lang.LegendreFour

namespace Sign2

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem fix_iv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (t : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR (CharSumGen.iv (2 * m) t) t = delta LibInt.intR t (ring (2 * m + 1 + 1)).zero + delta LibInt.intR t (ring (2 * m + 1 + 1)).one + delta LibInt.intR t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have one_nz := PowerSum.one_ne_zero' (2 * m + 1)
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := fun e => one_nz (by
    rw [← hh, show (K m).add h h = (K m).mul h ((K m).add (K m).one (K m).one) by lib_ring, e]; lib_ring)
  have d01 : (ring (2 * m + 1 + 1)).one ≠ ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := fun e => h2 (by rw [show (K m).add (K m).one (K m).one = (K m).add (K m).one ((K m).neg ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) by lib_ring, ← e]; lib_ring)
  have nz1 : ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun e => one_nz (by rw [show (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring, e]; lib_ring)
  by_cases ht : t = (ring (2 * m + 1 + 1)).zero
  · rw [ht, CharSumGen.iv_zero, Jac3.dl m _ _ rfl, Jac3.dz m _ _ (fun e => one_nz e.symm), Jac3.dz m _ _ (fun e => nz1 e.symm)]; rfl
  · rw [Jac3.dz m _ _ ht]
    have hw := CharSumGen.iv_mul (2 * m) hpr t ht
    by_cases e : (CharSumGen.iv (2 * m) t) = t
    · rw [Jac3.dl m _ _ e]
      have tt : (ring (2 * m + 1 + 1)).mul t t = (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one := by
        calc (ring (2 * m + 1 + 1)).mul t t = (ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) t) t := by rw [e]
          _ = (ring (2 * m + 1 + 1)).one := hw
          _ = _ := by lib_ring
      rcases SqCount.sq_eq m hpr _ _ tt with e1 | e1
      · rw [Jac3.dl m _ _ e1, Jac3.dz m _ _ (by rw [e1]; exact d01)]; rfl
      · rw [Jac3.dz m _ _ (by rw [e1]; exact fun e' => d01 e'.symm), Jac3.dl m _ _ e1]; rfl
    · rw [Jac3.dz m _ _ e]
      have n1 : t ≠ (ring (2 * m + 1 + 1)).one := fun e1 => e (by
        have hw1 := CharSumGen.iv_mul (2 * m) hpr (ring (2 * m + 1 + 1)).one one_nz
        rw [e1]; generalize (CharSumGen.iv (2 * m) (ring (2 * m + 1 + 1)).one) = w at hw1 ⊢
        calc w = (ring (2 * m + 1 + 1)).mul w (ring (2 * m + 1 + 1)).one := by lib_ring
          _ = (ring (2 * m + 1 + 1)).one := hw1)
      have n2 : t ≠ ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := fun e1 => e (by
        have hw' := CharSumGen.iv_mul (2 * m) hpr ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) nz1
        rw [e1]; generalize (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = w at hw' ⊢
        calc w = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by rw [hw']; lib_ring)
      rw [Jac3.dz m _ _ n1, Jac3.dz m _ _ n2]; rfl

theorem inv_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (F : Zp (2 * m + 1 + 1) → Int)
    (hF : ∀ t, F (CharSumGen.iv (2 * m) t) = F t) :
    sumK LibInt.intR F (L m) = 2 * sumK LibInt.intR (fun t => F t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) + F (ring (2 * m + 1 + 1)).zero + F (ring (2 * m + 1 + 1)).one + F ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have h3 : sumK LibInt.intR (fun t => F t * delta LibInt.intR (CharSumGen.iv (2 * m) t) t) (L m) = F (ring (2 * m + 1 + 1)).zero + F (ring (2 * m + 1 + 1)).one + F ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
    rw [sumK_ext LibInt.intR _ (fun t => LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (delta LibInt.intR t (ring (2 * m + 1 + 1)).zero) (F t)) (LibInt.intR.mul (delta LibInt.intR t (ring (2 * m + 1 + 1)).one) (F t)))
        (LibInt.intR.mul (delta LibInt.intR t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (F t))) (fun t => by
      rw [fix_iv m hpr h hh t, Genus2.addI, Genus2.addI, Genus2.mulI, Genus2.mulI, Genus2.mulI]; lib_int)]
    rw [sumK_add, sumK_add, pick LibInt.intR _ hcomp F, pick LibInt.intR _ hcomp F, pick LibInt.intR _ hcomp F, Genus2.addI, Genus2.addI]
  rw [LegendreFour.split3 m (fun t => (CharSumGen.iv (2 * m) t)) F, LegendreFour.swap_half m (fun t => (CharSumGen.iv (2 * m) t)) (CharSumGen.iv_iv (2 * m) hpr) F hF, h3]
  lib_int


theorem chi_two (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) : chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = 1 := by
  obtain ⟨_, _, _, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have e : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) s) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) s) := by
    rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) s) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) s) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i))
        ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one)))) by lib_ring,
      show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i) = (ring (2 * m + 1 + 1)).zero from hs, show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero from hi]; lib_ring
  have hne : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) s ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => h2 (by rw [show (K m).add (K m).one (K m).one = ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) from rfl, e, e0]; lib_ring)
  rw [e]; exact QChar.chi_sq m hpr _ hne

theorem T1_H (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : Jac1.T m (ring (2 * m + 1 + 1)).one = sumK LibInt.intR (fun t => Sign1.H m t) (L m) := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  unfold Sign1.H Sign1.R
  rw [sumK_ext LibInt.intR (fun t => chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) * sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * chi m x) (L m))
    (fun t => sumK LibInt.intR (fun x => chi m x * (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one))) (L m)) (fun t => by
      show LibInt.intR.mul _ _ = _
      rw [mul_sumK]; exact sumK_ext LibInt.intR _ _ (fun x => by rw [Genus2.mulI]; lib_int) _)]
  rw [sumK_swap]
  unfold Jac1.T
  refine sumK_ext LibInt.intR _ _ (fun x => ?_) _
  rw [show sumK LibInt.intR (fun t => chi m x * (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one))) (L m)
      = LibInt.intR.mul (chi m x) (sumK LibInt.intR (fun t => LibInt.intR.mul (delta LibInt.intR t ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) (chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one))) (L m)) by
        rw [mul_sumK]; exact sumK_ext LibInt.intR _ _ (fun t => by rw [delta_symm LibInt.intR t, Genus2.mulI, Genus2.mulI]) _,
    pick LibInt.intR _ hcomp (fun t => chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one)), Genus2.mulI,
    show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) x) x) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one x) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) (ring (2 * m + 1 + 1)).one) by lib_ring,
    chi_mul m hpr]

/-- **T(1) ≡ p − 5 (mod 16).** -/
theorem t1_mod (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) : ∃ Kq : Int, Jac1.T m (ring (2 * m + 1 + 1)).one = JacobMoment.P m + -5 + 16 * Kq := by
  obtain ⟨hi0, hs0, hsi, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have one_nz := PowerSum.one_ne_zero' (2 * m + 1)
  have hHi : ∀ t, Sign1.H m (CharSumGen.iv (2 * m) t) = Sign1.H m t := Sign1.H_inv m hpr
  have hE : ∀ t, Sign1.H m (CharSumGen.iv (2 * m) t) * Sign1.H m (CharSumGen.iv (2 * m) t) = Sign1.H m t * Sign1.H m t := fun t => by rw [hHi]
  have sH := inv_split m hpr h hh (Sign1.H m) hHi
  have sE := inv_split m hpr h hh (fun t => Sign1.H m t * Sign1.H m t) hE
  -- the three fixed points
  have R1 : Sign1.R m (ring (2 * m + 1 + 1)).one = 4 := by
    have := Sign1.R_pow m hpr h hh i s hi hs (ring (2 * m + 1 + 1)).one one_nz
    rw [show ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one by lib_ring] at this
    rw [this, show chi m (ring (2 * m + 1 + 1)).one = 1 by
      have := QChar.chi_sq m hpr (ring (2 * m + 1 + 1)).one one_nz; rwa [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).one by lib_ring] at this]; rfl
  have H0 : Sign1.H m (ring (2 * m + 1 + 1)).zero = 0 := by unfold Sign1.H; rw [Sign1.R_zero m hpr]; lib_int
  have H1 : Sign1.H m (ring (2 * m + 1 + 1)).one = 4 := by unfold Sign1.H; rw [R1, show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one = ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) from rfl, chi_two m hpr h hh i s hi hs]; rfl
  have Hm1 : Sign1.H m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 0 := by unfold Sign1.H; rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero by lib_ring, chi_zero]; lib_int
  rw [H0, H1, Hm1] at sH
  rw [H0, H1, Hm1] at sE
  -- Σ H² = Σ R² − R(−1)² = 4(p − 1) − 16
  have hR4 : Sign1.R m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * Sign1.R m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 16 := by
    have e := Sign1.R_pow m hpr h hh i s hi hs s hs0
    rw [show ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).mul s s)) = ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by
      rw [show ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).mul s s)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).neg i))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring,
        show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i) = (ring (2 * m + 1 + 1)).zero from hs, show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero from hi]; lib_ring] at e
    rw [e, show 4 * chi m s * (4 * chi m s) = 16 * (chi m s * chi m s) by lib_int, Jac5.chi_unit m hpr s hs0]; rfl
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have sEE : sumK LibInt.intR (fun t => Sign1.H m t * Sign1.H m t) (L m) = 4 * (JacobMoment.P m + -1) + -16 := by
    rw [sumK_ext LibInt.intR _ (fun t => LibInt.intR.add (Sign1.R m t * Sign1.R m t) (LibInt.intR.mul (-(Sign1.R m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * Sign1.R m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) (delta LibInt.intR t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)))) (fun t => by
      unfold Sign1.H
      rw [show chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) * Sign1.R m t * (chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) * Sign1.R m t) = (chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) * chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one)) * (Sign1.R m t * Sign1.R m t) by lib_int,
        QuadDiagonal.sqchi m hpr, Genus2.addI, Genus2.mulI]
      by_cases ht : t = ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)
      · rw [ht, Jac3.dl m _ _ rfl, Jac3.dl m _ _ (by lib_ring)]; lib_int
      · rw [Jac3.dz m _ _ ht, Jac3.dz m _ _ (fun e => ht (by rw [show t = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring, e]; lib_ring))]; lib_int)]
    rw [sumK_add, ← mul_sumK, hcomp, Sign1.RR_sum m hpr h hh i s hi hs, hR4, Genus2.addI, Genus2.mulI, Genus2.oneI]; lib_int
  rw [sEE] at sE
  -- 4H − H² = 32k pointwise
  have hk : ∀ t, 4 * Sign1.H m t + -(Sign1.H m t * Sign1.H m t) = 32 * (if Sign1.H m t = -4 then -1 else 0) := fun t => by
    rcases Sign1.H_val m hpr h hh i s hi hs t with e | e | e
    · rw [e, ite_neg' _ _ (fun e' => Int.noConfusion e')]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Int.noConfusion e')]; rfl
    · rw [e, ite_pos' _ _ rfl]; rfl
  have hA : 4 * sumK LibInt.intR (fun t => Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m)
      + -(sumK LibInt.intR (fun t => Sign1.H m t * Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m))
      = 32 * sumK LibInt.intR (fun t => (if Sign1.H m t = -4 then -1 else 0) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) := by
    have this := Jac6.sum3 m (fun t => Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (fun t => Sign1.H m t * Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t))
      (fun t => (if Sign1.H m t = -4 then -1 else 0) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) 4 (-1) (-32)
    rw [sumK_ext LibInt.intR _ (fun _ => (0 : Int)) (fun t => by
      show 4 * (Sign1.H m t * _) + -1 * (Sign1.H m t * Sign1.H m t * _) + -32 * (_ * _) = 0
      rw [show 4 * (Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) + -1 * (Sign1.H m t * Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) = (4 * Sign1.H m t + -(Sign1.H m t * Sign1.H m t)) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t) by lib_int, hk t]
      lib_int)] at this
    have z : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (0 : Int)) (L m) = 0 := zsum0 _
    rw [z] at this
    calc _ = (4 * sumK LibInt.intR (fun t => Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m)
          + -1 * sumK LibInt.intR (fun t => Sign1.H m t * Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m)
          + -32 * sumK LibInt.intR (fun t => (if Sign1.H m t = -4 then -1 else 0) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m))
          + 32 * sumK LibInt.intR (fun t => (if Sign1.H m t = -4 then -1 else 0) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) := by lib_int
      _ = _ := by rw [← this]; lib_int
  rw [T1_H m hpr, sH]
  generalize sumK LibInt.intR (fun t => Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) = A at hA ⊢
  generalize sumK LibInt.intR (fun t => Sign1.H m t * Sign1.H m t * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) = B at hA sE
  generalize sumK LibInt.intR (fun t => (if Sign1.H m t = -4 then -1 else 0) * LegendreFour.ltI m t (CharSumGen.iv (2 * m) t)) (L m) = C at hA
  refine ⟨C, ?_⟩
  -- 2B = 4(P − 1) − 32, 4A = B + 32C
  have hB : B + -(2 * (JacobMoment.P m + -1) + -16) = 0 := Jac7a.kill 1 _ (by
    show (2 : Int) * _ = 0
    rw [show (2 : Int) * (B + -(2 * (JacobMoment.P m + -1) + -16)) = 2 * B + 0 * 0 + 4 * 4 + 0 * 0 + -(4 * (JacobMoment.P m + -1) + -16) by lib_int, ← sE]; lib_int)
  have hA2 : 2 * A + -((JacobMoment.P m + -1) + -8 + 16 * C) = 0 := Jac7a.kill 1 _ (by
    show (2 : Int) * _ = 0
    calc (2 : Int) * (2 * A + -((JacobMoment.P m + -1) + -8 + 16 * C)) = (4 * A + -B + -(32 * C)) + (B + -(2 * (JacobMoment.P m + -1) + -16)) := by lib_int
      _ = 0 := by rw [hA, hB]; lib_int)
  calc 2 * A + 0 + 4 + 0 = (2 * A + -((JacobMoment.P m + -1) + -8 + 16 * C)) + ((JacobMoment.P m + -1) + -8 + 16 * C) + 4 := by lib_int
    _ = _ := by rw [hA2]; lib_int
end Sign2

#print axioms Sign2.fix_iv
#print axioms Sign2.inv_split
#print axioms Sign2.chi_two
#print axioms Sign2.T1_H
#print axioms Sign2.t1_mod
