/-
  lang/T5Done — T43, cycle 381: G5 for the order-5 Tate family, unconditional — 5 | #E(𝔽_p) for E(t, t), t ≠ 0,
  t² − 11t − 1 ≠ 0.

  The fixed-point lemma by small equations instead of a large Bezout identity (lang/T5Fix ran out of memory on Kamiak because
  lib_ring expands large integer coefficients): at a generic fixed point τP = P also τ³P = P and τ⁴P = P, and the closed forms
  x(P + 3T) = ty/(y − tx), x(P + 4T) = (t² − tx)/y, x(P + T) = t(x − t)/(−t + (1 − t)x + y) give
      y = t − x − x²,   x³ + x² − 2tx + t² = 0,   (1 − t)x² − 3tx + 2t² = 0,
  whose resultant is −t⁵(t² − 11t − 1) = A·(…) + B·(…) with small A, B.
    halfk1 … halfk4, fixg5, onG_fix5', g5t
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.T5Count

namespace T5LF

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map G7Tate1 Pairs Orbit5
open G7LF (tauG tauG_some tauG_gen tauG_off glue onG onG_on onG_off onG_tau fst_ne snd_ne yroot tO tT1)
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem halfk1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m (a) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ a) : tauG m (a) (a) (some (x, y)) = some ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)))) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1x := step1x m hpr
  have s1l := step1l m hpr
  have s2x := step2x m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4x := step4x m hpr
  have s4l := step4l m hpr
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 hb
  have ix : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x h0
  have xj0 : (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).mul (iv m x) x := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := ix
  have xj1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X1d m a x y)) (X1d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X1n m a x y)) (X1n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X1d, iv_mul_self m hpr _ n_X1n]; lib_ring
  have nx1 : (ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X1n (iv_nz m hpr _ n_X1d)
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m (a) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr (a) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have key : tauG m (a) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x)) = some ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)))) := by
    rw [g0.1]
  rw [e0] at key
  exact key

theorem halfk3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m (a) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ a) : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, y)))) = some ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)))) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1x := step1x m hpr
  have s1l := step1l m hpr
  have s2x := step2x m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4x := step4x m hpr
  have s4l := step4l m hpr
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb
  have n_L2d : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hb
  have n_L3d : L3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L3d m hpr a x y hc h0 hb
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 hb
  have n_X2d : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc h0 hb
  have n_X2n : X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2n m hpr a x y hc ht0 h0 hb
  have n_X3d : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hc h0 hb
  have n_X3n : X3n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3n m hpr a x y hc ht0 h0 hb
  have ix : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x h0
  have xj0 : (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).mul (iv m x) x := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := ix
  have xj1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X1d m a x y)) (X1d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X1n m a x y)) (X1n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X1d, iv_mul_self m hpr _ n_X1n]; lib_ring
  have nx1 : (ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X1n (iv_nz m hpr _ n_X1d)
  have xj2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X2d m a x y)) (X2d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X2n m a x y)) (X2n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X2d, iv_mul_self m hpr _ n_X2n]; lib_ring
  have nx2 : (ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X2n (iv_nz m hpr _ n_X2d)
  have xj3 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X3d m a x y)) (X3d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X3n m a x y)) (X3n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X3d, iv_mul_self m hpr _ n_X3n]; lib_ring
  have nx3 : (ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X3n (iv_nz m hpr _ n_X3d)
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m (a) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr (a) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (s1x a x y hc n_L1d n_X1n) (s1l a x y hc n_L2d n_L1d n_X2n) xj2
  have g2 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) g1.2 nx2 xj2 (s2x a x y hc n_L2d n_X2n n_X3d) (s2l a x y hc n_L3d n_L2d n_X3n) xj3
  have key : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x)))) = some ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)))) := by
    rw [g0.1, g1.1, g2.1]
  rw [e0] at key
  exact key

theorem halfk4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m (a) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ a) : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, y))))) = some ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)))) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1x := step1x m hpr
  have s1l := step1l m hpr
  have s2x := step2x m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4x := step4x m hpr
  have s4l := step4l m hpr
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb
  have n_L2d : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hb
  have n_L3d : L3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L3d m hpr a x y hc h0 hb
  have n_L4d : L4d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L4d m hpr a x y h0
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 hb
  have n_X2d : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc h0 hb
  have n_X2n : X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2n m hpr a x y hc ht0 h0 hb
  have n_X3d : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hc h0 hb
  have n_X3n : X3n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3n m hpr a x y hc ht0 h0 hb
  have n_X4d : X4d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X4d m hpr a x y hc h0 hb
  have n_X4n : X4n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X4n m hpr a x y ht0 hb
  have ix : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x h0
  have xj0 : (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).mul (iv m x) x := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := ix
  have xj1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X1d m a x y)) (X1d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X1n m a x y)) (X1n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X1d, iv_mul_self m hpr _ n_X1n]; lib_ring
  have nx1 : (ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X1n (iv_nz m hpr _ n_X1d)
  have xj2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X2d m a x y)) (X2d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X2n m a x y)) (X2n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X2d, iv_mul_self m hpr _ n_X2n]; lib_ring
  have nx2 : (ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X2n (iv_nz m hpr _ n_X2d)
  have xj3 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X3d m a x y)) (X3d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X3n m a x y)) (X3n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X3d, iv_mul_self m hpr _ n_X3n]; lib_ring
  have nx3 : (ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X3n (iv_nz m hpr _ n_X3d)
  have xj4 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X4d m a x y)) (X4d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X4n m a x y)) (X4n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X4d, iv_mul_self m hpr _ n_X4n]; lib_ring
  have nx4 : (ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X4n (iv_nz m hpr _ n_X4d)
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m (a) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr (a) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (s1x a x y hc n_L1d n_X1n) (s1l a x y hc n_L2d n_L1d n_X2n) xj2
  have g2 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) g1.2 nx2 xj2 (s2x a x y hc n_L2d n_X2n n_X3d) (s2l a x y hc n_L3d n_L2d n_X3n) xj3
  have g3 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) g2.2 nx3 xj3 (s3x a x y hc n_L3d n_X3n n_X4d) (s3l a x y hc n_L4d n_L3d n_X4n) xj4
  have key : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x))))) = some ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)))) := by
    rw [g0.1, g1.1, g2.1, g3.1]
  rw [e0] at key
  exact key

/-- a fixed point of τ at a generic point of E(t, t) forces t⁵(t² − 11t − 1) = 0. -/
theorem fixg5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m (a) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ a) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero)
    (h : tauG m (a) (a) (some (x, y)) = some (x, y)) : False := by
  have hk1 := h
  have hk2 : tauG m (a) (a) (tauG m (a) (a) (some (x, y))) = some (x, y) := by rw [h, h]
  have hk3 : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, y)))) = some (x, y) := by rw [h, h, h]
  have hk4 : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, y))))) = some (x, y) := by rw [h, h, h, h]
  have f1 : (ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y)) = x := by
    have h' := hk1
    rw [halfk1 m hpr a x y hc ht0 h0 hb] at h'
    exact congrArg Prod.fst (Option.some.inj h')
  have nd1 : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have ew1 : (ring (2 * m + 1 + 1)).mul (iv m (X1d m a x y)) (X1d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nd1
  have k1 : X1n m a x y = (ring (2 * m + 1 + 1)).mul x (X1d m a x y) := by
    calc X1n m a x y = (ring (2 * m + 1 + 1)).mul (X1n m a x y) ((ring (2 * m + 1 + 1)).mul (iv m (X1d m a x y)) (X1d m a x y)) := by rw [ew1]; lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) (X1d m a x y) := by lib_ring
      _ = _ := by rw [f1]
  have f3 : (ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)) = x := by
    have h' := hk3
    rw [halfk3 m hpr a x y hc ht0 h0 hb] at h'
    exact congrArg Prod.fst (Option.some.inj h')
  have nd3 : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hc h0 hb
  have ew3 : (ring (2 * m + 1 + 1)).mul (iv m (X3d m a x y)) (X3d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nd3
  have k3 : X3n m a x y = (ring (2 * m + 1 + 1)).mul x (X3d m a x y) := by
    calc X3n m a x y = (ring (2 * m + 1 + 1)).mul (X3n m a x y) ((ring (2 * m + 1 + 1)).mul (iv m (X3d m a x y)) (X3d m a x y)) := by rw [ew3]; lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) (X3d m a x y) := by lib_ring
      _ = _ := by rw [f3]
  have f4 : (ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y)) = x := by
    have h' := hk4
    rw [halfk4 m hpr a x y hc ht0 h0 hb] at h'
    exact congrArg Prod.fst (Option.some.inj h')
  have nd4 : X4d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X4d m hpr a x y hc h0 hb
  have ew4 : (ring (2 * m + 1 + 1)).mul (iv m (X4d m a x y)) (X4d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nd4
  have k4 : X4n m a x y = (ring (2 * m + 1 + 1)).mul x (X4d m a x y) := by
    calc X4n m a x y = (ring (2 * m + 1 + 1)).mul (X4n m a x y) ((ring (2 * m + 1 + 1)).mul (iv m (X4d m a x y)) (X4d m a x y)) := by rw [ew4]; lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) (X4d m a x y) := by lib_ring
      _ = _ := by rw [f4]
  have z1 : (ring (2 * m + 1 + 1)).add (X1n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X1d m a x y))) = (ring (2 * m + 1 + 1)).zero := by rw [k1]; lib_ring
  have z3 : (ring (2 * m + 1 + 1)).add (X3n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X3d m a x y))) = (ring (2 * m + 1 + 1)).zero := by rw [k3]; lib_ring
  have z4 : (ring (2 * m + 1 + 1)).add (X4n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X4d m a x y))) = (ring (2 * m + 1 + 1)).zero := by rw [k4]; lib_ring
  have hH2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (a))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (X1n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X1d m a x y))))) ((ring (2 * m + 1 + 1)).add (X4n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X4d m a x y)))) := by
          unfold X1n X1d X4n X4d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [z1, z4]; lib_ring
  have zA : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x)))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (X3n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X3d m a x y)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (X4n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X4d m a x y))))) := by
          unfold X3n X3d X4n X4d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [z3, z4]; lib_ring
  have hy : y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x))) := by
    rcases mul_eq_zero m hpr _ _ zA with e | e
    · exact absurd e ht0
    · calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x)))) := by lib_ring
        _ = _ := by rw [e]; lib_ring
  rw [hy] at z4
  have hH6 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (x))))) ((ring (2 * m + 1 + 1)).mul (a) (a)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add (X4n m a x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X4d m a x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x))))))) := by unfold X4n X4d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := z4
  have key : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)) (a)) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)))) (x))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (x))))) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) (a)) (a)))) (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).mul (x) (x)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (a))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hH6, hH2]; lib_ring
  exact neg_ne m _ (mul_ne m hpr _ _ (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 ht0)))) hD) key

theorem onG_fixg5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : tauG m (a) (a) P = P) : onG m (a) (a) P = 0 := by
  cases P with
  | none => exact absurd h (fun e => by cases e)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) y)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul x x)))
    · exfalso
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tauG_some, ite_pos' _ _ hc, ite_pos' _ _ h0] at h
        by_cases hy : y = (ring (2 * m + 1 + 1)).zero
        · rw [ite_pos' _ _ hy, h0] at h
          exact fst_ne m _ _ ht0 h
        · rw [ite_neg' _ _ hy] at h
          cases h
      · by_cases hb : x = (a)
        · rw [hb] at hc h
          rcases yroot m hpr y (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (a) (a)) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e] at h
          · rw [tT3 m a ht0] at h
            exact fst_ne m _ _ (fun e' => ht0 (show (ring (2 * m + 1 + 1)).zero = a from e').symm) h
          · rw [tT2 m hpr a ht0] at h
            exact snd_ne m _ _ (fun e' => mul_ne m hpr _ _ ht0 ht0 (show (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).mul a a from e').symm) h
        ·           exact fixg5 m hpr a x y hc ht0 h0 hb hD (by rw [h])
    · exact onG_off m _ _ x y hc

theorem g5t (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
     (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt5 m a) (pL m) = 5 * k := by
  have e : sumK LibInt.intR (onG m (a) (a)) (ptsL m) = 1 + sumK LibInt.intR (cnt5 m a) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onG m (a) (a)) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, Orbit5.orbit5 (ptsL m) (complete_pts m) (code m) (code_inj m) (tauG m (a) (a)) (tau5 m hpr a ht0)
    (onG m (a) (a)) (onG_tau m hpr _ _) (onG_fixg5 m hpr a ht0 hD)⟩

end T5LF
#print axioms T5LF.halfk1
#print axioms T5LF.halfk3
#print axioms T5LF.halfk4
#print axioms T5LF.fixg5
#print axioms T5LF.onG_fixg5
#print axioms T5LF.g5t
