/-
  lang/Jac4 — T48, cycle 729: **the inversion x ↦ λ/x in the Jacobsthal family** (OPEN 256a-split, J3 and J4):
    inv_pt    (λw)⁵ + c(λw) = λc·w⁶·(x⁵ + c′x),  wx = 1, c′ = λ⁴/c
    inv_sub   c, λ ≠ 0:  T(c) = χ(λc)·T(λ⁴/c)
    zero_cls  c = d², χ(d) = −1  ⇒  T(c) = 0                          (J3: squares that are not 4th powers)
    inv_cls   T(c) = χ(c)·T(1/c), so T(c)² = T(1/c)²                  (J4)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jac3

namespace Jac4

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem inv_pt (l c ic w x : Zp (2 * m + 1 + 1)) (hw : ((ring (2 * m + 1 + 1)).mul w x) = (ring (2 * m + 1 + 1)).one) (hc : ((ring (2 * m + 1 + 1)).mul c ic) = (ring (2 * m + 1 + 1)).one) :
    ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l w) ((ring (2 * m + 1 + 1)).mul l w)) ((ring (2 * m + 1 + 1)).mul l w)) ((ring (2 * m + 1 + 1)).mul l w)) ((ring (2 * m + 1 + 1)).mul l w)) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul l w))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l c) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul w w)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul l l)) ic) x)) := by
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l c) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul w w)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul l l)) ic) x))
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l c) w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w x) ((ring (2 * m + 1 + 1)).mul w x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w x) ((ring (2 * m + 1 + 1)).mul w x))) ((ring (2 * m + 1 + 1)).mul w x)))
          ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul l l)) ((ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) w)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w x) ((ring (2 * m + 1 + 1)).mul c ic))) := by lib_ring
  rw [e, hw, hc]; lib_ring

theorem one_mid (A X : Int) : A * 1 * X = A * X := by lib_int

theorem inv_sub (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c l : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) :
    Jac1.T m c = chi m ((ring (2 * m + 1 + 1)).mul l c) * Jac1.T m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul l l)) (CharSumGen.iv (2 * m) c)) := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have hic := CharSumGen.iv_mul (2 * m) hpr c hc
  have hcc : (ring (2 * m + 1 + 1)).mul c (CharSumGen.iv (2 * m) c) = (ring (2 * m + 1 + 1)).one := by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact hic
  have hil := CharSumGen.iv_mul (2 * m) hpr l hl
  have sig : ∀ x, (ring (2 * m + 1 + 1)).mul l (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).mul l (CharSumGen.iv (2 * m) x))) = x := fun x => by
    rw [CharSumGen.iv_mulmul, CharSumGen.iv_iv (2 * m) hpr x,
      show (ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) l) x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) l) l) x by lib_ring, hil]; lib_ring
  unfold Jac1.T
  rw [← reindex LibInt.intR _ hcomp (fun x => (ring (2 * m + 1 + 1)).mul l (CharSumGen.iv (2 * m) x)) (fun x => (ring (2 * m + 1 + 1)).mul l (CharSumGen.iv (2 * m) x)) sig sig]
  show _ = LibInt.intR.mul _ _
  rw [mul_sumK]
  refine sumK_ext LibInt.intR _ _ (fun x => ?_) _
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero, show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul l (ring (2 * m + 1 + 1)).zero))) = (ring (2 * m + 1 + 1)).zero by lib_ring, chi_zero,
      show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul l l)) (CharSumGen.iv (2 * m) c)) (ring (2 * m + 1 + 1)).zero)) = (ring (2 * m + 1 + 1)).zero by lib_ring, chi_zero, Genus2.mulI]; lib_int
  · have hw := CharSumGen.iv_mul (2 * m) hpr x hx
    have hw0 : (CharSumGen.iv (2 * m) x) ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by rw [← hw, e]; lib_ring)
    generalize (CharSumGen.iv (2 * m) x) = w at hw hw0 ⊢
    generalize (CharSumGen.iv (2 * m) c) = ic at hcc ⊢
    rw [inv_pt m l c ic w x hw hcc, chi_mul m hpr,
      show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).mul w w)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) w) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) w) by lib_ring]
    have hw3 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) w ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
      rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
      · rcases G4Gen.mul_eq_zero m hpr _ _ e1 with e2 | e2 <;> exact hw0 e2
      · exact hw0 e1
    rw [chi_mul m hpr ((ring (2 * m + 1 + 1)).mul l c), QChar.chi_sq m hpr _ hw3]
    rw [Genus2.mulI]; exact one_mid _ _

/-- **J3: c = d², χ(d) = −1 ⇒ T(c) = 0.** -/
theorem zero_cls (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d : Zp (2 * m + 1 + 1)) (hd : chi m d = -1) :
    Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) = 0 := by
  have hd0 : d ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [e, chi_zero] at hd; exact Int.noConfusion hd
  have hdd : (ring (2 * m + 1 + 1)).mul d d ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1 <;> exact hd0 e1
  have e := inv_sub m hpr ((ring (2 * m + 1 + 1)).mul d d) d hdd hd0
  have hiv := CharSumGen.iv_mul (2 * m) hpr _ hdd
  have hc' : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul d d) ((ring (2 * m + 1 + 1)).mul d d)) (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).mul d d)) = (ring (2 * m + 1 + 1)).mul d d := by
    rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul d d) ((ring (2 * m + 1 + 1)).mul d d)) (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).mul d d)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).mul d d)) ((ring (2 * m + 1 + 1)).mul d d)) ((ring (2 * m + 1 + 1)).mul d d) by lib_ring, hiv]; lib_ring
  rw [hc', show (ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul d d) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul d d) d by lib_ring, Genus2.chi_sq_mul m hpr d d hd0, hd] at e
  -- T = −T
  have h2 : Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) + Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) = 0 := by
    rw [show Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) + Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) = Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) + -1 * -1 * Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) by lib_int]
    rw [show -1 * -1 * Jac1.T m ((ring (2 * m + 1 + 1)).mul d d) = -1 * (-1 * Jac1.T m ((ring (2 * m + 1 + 1)).mul d d)) by lib_int, ← e]; lib_int
  exact QChar.int_two_zero _ h2

/-- **J4: T(c) = χ(c)·T(1/c).** -/
theorem inv_cls (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    Jac1.T m c = chi m c * Jac1.T m (CharSumGen.iv (2 * m) c) := by
  have e := inv_sub m hpr c (ring (2 * m + 1 + 1)).one hc (PowerSum.one_ne_zero' (2 * m + 1))
  rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (CharSumGen.iv (2 * m) c) = (CharSumGen.iv (2 * m) c) by lib_ring,
    show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one c = c by lib_ring] at e
  exact e

end Jac4

#print axioms Jac4.inv_pt
#print axioms Jac4.one_mid
#print axioms Jac4.inv_sub
#print axioms Jac4.zero_cls
#print axioms Jac4.inv_cls
