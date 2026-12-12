/-
  lang/CM2 — T48, cycle 600: **the CM curve y² = x³ + 4x² + 2x (CM by ℤ[√−2])**: for every odd prime p,
    S := Σ_x χ(x³ + 4x² + 2x) = χ(−2)·S,
  so a_p = −S = 0 whenever −2 is not a square mod p (p ≡ 5, 7 mod 8: the primes inert in ℚ(√−2)).
  Proof: the 2-isogeny Isog2.isog2 with (a, b) = (4, 2) gives S = Σχ(x(x² − 8x + 8)), and x ↦ −2x turns x(x² − 8x + 8) into −8·x(x² + 4x + 2).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Isog2
import lang.Prim32

namespace SqCount

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)

include hpr in
/-- Σ_x F(cx) = Σ_x F(x) for c ≠ 0. -/
theorem scale_sum (F : Zp (2 * m + 1 + 1) → Int) (c : Zp (2 * m + 1 + 1)) (hc0 : c ≠ (K m).zero) :
    sumK LibInt.intR (fun x => F ((K m).mul c x)) (L m) = sumK LibInt.intR F (L m) := by
  have hi := iv_mul_self m hpr c hc0
  exact reindex LibInt.intR _ (complL m) (fun x => (K m).mul c x) (fun y => (K m).mul (iv m c) y)
    (fun x => by show (K m).mul (iv m c) ((K m).mul c x) = x
                 calc _ = (K m).mul ((K m).mul (iv m c) c) x := by lib_ring
                   _ = x := by rw [hi]; lib_ring)
    (fun y => by show (K m).mul c ((K m).mul (iv m c) y) = y
                 calc _ = (K m).mul ((K m).mul (iv m c) c) y := by lib_ring
                   _ = y := by rw [hi]; lib_ring) F

include hpr in
/-- **S = χ(−2)·S** for y² = x³ + 4x² + 2x. -/
theorem cm2_sym :
    sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (L m) = chi m ((K m).neg ((K m).add (K m).one (K m).one)) * sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (L m) := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  have hn2 : (K m).neg ((K m).add (K m).one (K m).one) ≠ (K m).zero := fun e => h2 (by calc (K m).add (K m).one (K m).one = (K m).neg ((K m).neg ((K m).add (K m).one (K m).one)) := by lib_ring
    _ = _ := by rw [e]; lib_ring)
  have e : ∀ t, chi m ((K m).mul ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t) ((K m).add ((K m).add ((K m).mul ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t) ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t))
      ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t)))))
      ((K m).add ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one))) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add (K m).one (K m).one)))))) = chi m ((K m).neg ((K m).add (K m).one (K m).one)) * chi m ((K m).mul t ((K m).add ((K m).add ((K m).mul t t) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) t)) ((K m).add (K m).one (K m).one))) := fun t => by
    rw [show (K m).mul ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t) ((K m).add ((K m).add ((K m).mul ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t) ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t))
      ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) t)))))
      ((K m).add ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one))) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add (K m).one (K m).one))))) =
      (K m).mul ((K m).neg ((K m).add (K m).one (K m).one)) ((K m).mul ((K m).mul ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).mul t ((K m).add ((K m).add ((K m).mul t t) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) t)) ((K m).add (K m).one (K m).one)))) by lib_ring,
      chi_mul m hpr, chi_mul m hpr, chi_sq m hpr _ h2]
    show _ * (1 * _) = _; lib_int
  calc _ = _ := isog2 m hpr ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add (K m).one (K m).one) h2
    _ = _ := (scale_sum m hpr _ ((K m).neg ((K m).add (K m).one (K m).one)) hn2).symm
    _ = _ := sumK_ext _ _ _ e _
    _ = _ := (mul_sumK LibInt.intR _ _ _).symm

include hpr in
/-- **a_p = 0 at the primes where −2 is not a square.** -/
theorem cm2_inert (h : chi m ((K m).neg ((K m).add (K m).one (K m).one)) = -1) : sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (L m) = 0 := by
  have hs := cm2_sym m hpr
  rw [h] at hs
  generalize sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (L m) = S at hs ⊢
  exact Hecke32.two_cancel S 0 (by calc 2 * S = S + S := by lib_int
    _ = -1 * S + S := by rw [← hs]
    _ = 2 * 0 := by lib_int)

end SqCount

#print axioms SqCount.scale_sum
#print axioms SqCount.cm2_sym
#print axioms SqCount.cm2_inert
