/-
  lang/T6Count — T43, cycle 380: G5 for the order-6 Tate family — 6 | #E(𝔽_p) for E: y² + (1 − t)xy − (t + t²)y = x³ − (t + t²)x²,
  t ≠ 0, −1, p odd, 9t + 1 ≠ 0 (discriminant t⁶(t + 1)³(9t + 1)), modulo the three large step identities (lang/T6Big, Kamiak).

    chain6, half2, half3   τ⁶P = P, τ²P and τ³P in closed form at the generic points (x ∉ {0, t, t + t²})
    fix23                  τ²P = P or τ³P = P at a generic point gives u = t(1 + 3t)x − t²(1 + t) = 0 and
                           q = x² − 3t(1 + t)x + 2t²(1 + t) = 0, and t⁵(1 + t)(9t + 1) = t²(1 + 3t)²q − u(u − t²(1 + t)(1 + 9t))
    tau6, onG_fix6, g6t_of  τ⁶ = id; torsion cycle O → (0, 0) → (b, bc) → (c, b − c) → (b, 0) → (0, b) → O; H = 0 on τ²- and
                           τ³-fixed points; 1 + #E_aff(𝔽_p) = 6k   (Orbit6.orbit6)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.T6LF
import lang.Orbit6

namespace T6LF

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map G7Tate1 Pairs Orbit5
open G7LF (tauG tauG_some tauG_gen tauG_off glue onG onG_on onG_off onG_tau fst_ne snd_ne yroot tO tT1)
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

/-- the statements of the three large step identities (lang/T6Big). -/
def Big6 : Prop :=
    (∀ (a x y : Zp (2 * m + 1 + 1)), cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y → L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero → X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero → X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y)))) = (ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ∧
    (∀ (a x y : Zp (2 * m + 1 + 1)), cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y → L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero → X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero → X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y)))) = (ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ∧
    (∀ (a x y : Zp (2 * m + 1 + 1)), cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y → L4d m a x y ≠ (ring (2 * m + 1 + 1)).zero → X4n m a x y ≠ (ring (2 * m + 1 + 1)).zero → X5d m a x y ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y)))) = (ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y)))

theorem chain6 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (hcc : x ≠ a) : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, y))))))) = some (x, y) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1l := step1l m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4l := step4l m hpr
  have s5x := step5x m hpr
  have s5l := step5l m hpr
  obtain ⟨s1x, s2x, s4x⟩ := hB
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb hcc
  have n_L2d : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hc h0 hb hcc
  have n_L3d : L3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L3d m hpr a x y hc h0 hb hcc
  have n_L4d : L4d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L4d m hpr a x y hc h0 hb hcc
  have n_L5d : L5d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L5d m hpr a x y h0
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 htm hb
  have n_X2d : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc hb
  have n_X2n : X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2n m hpr a x y hc ht0 htm h0 hb hcc
  have n_X3d : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hcc
  have n_X3n : X3n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3n m hpr a x y ht0 hb
  have n_X4d : X4d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X4d m hpr a x y hc hb
  have n_X4n : X4n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X4n m hpr a x y hc ht0 htm h0 hb hcc
  have n_X5d : X5d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X5d m hpr a x y hc h0 hb
  have n_X5n : X5n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X5n m hpr a x y ht0 htm hb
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
  have xj5 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y))) ((ring (2 * m + 1 + 1)).mul (X5d m a x y) (iv m (X5n m a x y))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y))) ((ring (2 * m + 1 + 1)).mul (X5d m a x y) (iv m (X5n m a x y))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m (X5d m a x y)) (X5d m a x y)) ((ring (2 * m + 1 + 1)).mul (iv m (X5n m a x y)) (X5n m a x y)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [iv_mul_self m hpr _ n_X5d, iv_mul_self m hpr _ n_X5n]; lib_ring
  have nx5 : (ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y)) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ n_X5n (iv_nz m hpr _ n_X5d)
  have xj6 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).mul (iv m x) x := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := ix
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (s1x a x y hc n_L1d n_X1n n_X2d) (s1l a x y hc n_L2d n_X2n) xj2
  have g2 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) g1.2 nx2 xj2 (s2x a x y hc n_L2d n_X2n n_X3d) (s2l a x y hc n_L3d n_L2d n_X3n) xj3
  have g3 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) g2.2 nx3 xj3 (s3x a x y hc n_L3d n_X3n n_X4d) (s3l a x y hc n_L4d n_X4n) xj4
  have g4 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) ((ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y))) ((ring (2 * m + 1 + 1)).mul (L5n m a x y) (iv m (L5d m a x y))) ((ring (2 * m + 1 + 1)).mul (X5d m a x y) (iv m (X5n m a x y))) g3.2 nx4 xj4 (s4x a x y hc n_L4d n_X4n n_X5d) (s4l a x y hc n_L5d n_L4d n_X5n) xj5
  have g5 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X5n m a x y) (iv m (X5d m a x y))) ((ring (2 * m + 1 + 1)).mul (L5n m a x y) (iv m (L5d m a x y))) ((ring (2 * m + 1 + 1)).mul (X5d m a x y) (iv m (X5n m a x y))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) g4.2 nx5 xj5 (s5x a x y hc n_L5d n_X5n) (s5l a x y hc h0) xj6
  have key : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x))))))) = some ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one))) := by
    rw [g0.1, g1.1, g2.1, g3.1, g4.1, g5.1]
  rw [e0] at key
  rw [key]
  exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one) = x by lib_ring) (show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) = y by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring))

theorem half2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (hcc : x ≠ a) : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, y))) = some ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)))) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1l := step1l m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4l := step4l m hpr
  have s5x := step5x m hpr
  have s5l := step5l m hpr
  obtain ⟨s1x, s2x, s4x⟩ := hB
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb hcc
  have n_L2d : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hc h0 hb hcc
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 htm hb
  have n_X2d : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc hb
  have n_X2n : X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2n m hpr a x y hc ht0 htm h0 hb hcc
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
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (s1x a x y hc n_L1d n_X1n n_X2d) (s1l a x y hc n_L2d n_X2n) xj2
  have key : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x))) = some ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)))) := by
    rw [g0.1, g1.1]
  rw [e0] at key
  exact key

theorem half3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (hcc : x ≠ a) : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, y)))) = some ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)))) := by
  have s0x := step0x m hpr
  have s0l := step0l m hpr
  have s1l := step1l m hpr
  have s2l := step2l m hpr
  have s3x := step3x m hpr
  have s3l := step3l m hpr
  have s4l := step4l m hpr
  have s5x := step5x m hpr
  have s5l := step5l m hpr
  obtain ⟨s1x, s2x, s4x⟩ := hB
  have n_L1d : L1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L1d m hpr a x y hc h0 hb hcc
  have n_L2d : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hc h0 hb hcc
  have n_L3d : L3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L3d m hpr a x y hc h0 hb hcc
  have n_X1d : X1d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1d m hpr a x y hc h0 hb
  have n_X1n : X1n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X1n m hpr a x y ht0 htm hb
  have n_X2d : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc hb
  have n_X2n : X2n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2n m hpr a x y hc ht0 htm h0 hb hcc
  have n_X3d : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hcc
  have n_X3n : X3n m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3n m hpr a x y ht0 hb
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
  have c0 : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (s0x a x y hc h0 n_X1d) (s0l a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (s1x a x y hc n_L1d n_X1n n_X2d) (s1l a x y hc n_L2d n_X2n) xj2
  have g2 := glue m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) g1.2 nx2 xj2 (s2x a x y hc n_L2d n_X2n n_X3d) (s2l a x y hc n_L3d n_L2d n_X3n) xj3
  have key : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x)))) = some ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)))) := by
    rw [g0.1, g1.1, g2.1]
  rw [e0] at key
  exact key


theorem nzB (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)) ≠ (ring (2 * m + 1 + 1)).zero := by
  have e : (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)) = (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one) := by lib_ring
  rw [e]; exact mul_ne m hpr _ _ ht0 htm

theorem tT2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) :
    tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a))) = some (a, (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) := by
  rw [tauG_gen m _ _ _ _ (by unfold cB; lib_ring) (nzB m hpr a ht0 htm)]
  have hl : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (nzB m hpr a ht0 htm)
  have e1 : tx7 m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) = a := by
    unfold tx7
    generalize iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) = l at hl ⊢
    have gl : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a (l)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))) = (ring (2 * m + 1 + 1)).zero := by
      first
      | (calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
      | (calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
    calc _ = (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l))) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a (l)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))))) := by lib_ring
        _ = a := by rw [gl]; lib_ring
  have e2 : ty7 m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a)) := by
    unfold ty7
    generalize iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) = l at hl ⊢
    have gl : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a (l)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))) = (ring (2 * m + 1 + 1)).zero := by
      first
      | (calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
      | (calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg (a)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l (l))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l (l))))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l (l)))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a (l)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a)) := by rw [gl]; lib_ring
  rw [e1, e2]

theorem tT3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) :
    tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (a, (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a)))) = some ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)), (ring (2 * m + 1 + 1)).zero) := by
  rw [tauG_gen m _ _ _ _ (by unfold cB; lib_ring) (ht0)]
  have hl : (ring (2 * m + 1 + 1)).mul (iv m (a)) (a) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (ht0)
  have e1 : tx7 m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) = (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)) := by
    unfold tx7
    generalize iv m (a) = l at hl ⊢
    have gl : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (l)) = (ring (2 * m + 1 + 1)).zero := by
      first
      | (calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l (a)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
      | (calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l (a)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul a (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l))) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (l)))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)) := by rw [gl]; lib_ring
  have e2 : ty7 m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) = (ring (2 * m + 1 + 1)).zero := by
    unfold ty7
    generalize iv m (a) = l at hl ⊢
    have gl : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (l)) = (ring (2 * m + 1 + 1)).zero := by
      first
      | (calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l (a)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
      | (calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul l (a)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring)
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg (a)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a (l))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l (l))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l (l))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (l)))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [gl]; lib_ring
  rw [e1, e2]

theorem tT4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) :
    tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))), (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) := by
  rw [tauG_gen m _ _ _ _ (by unfold cB; lib_ring) (nzB m hpr a ht0 htm)]
  unfold tx7 ty7
  exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) = (ring (2 * m + 1 + 1)).zero by lib_ring)
    (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) (iv m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))))))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) by lib_ring))

theorem tT5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some ((ring (2 * m + 1 + 1)).zero, ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) = none := by
  rw [tauG_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) by lib_ring), ite_pos' _ _ rfl, ite_neg' _ _ (nzB m hpr a ht0 htm)]

/-- the endgame: u = 0, q = 0 force t⁵(1 + t)(9t + 1) = 0. -/
theorem endgame (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero)
    (hu : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero) (hq : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero) : False := by
  have key : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)))))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hu, hq]; lib_ring
  exact mul_ne m hpr _ _ (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 (mul_ne m hpr _ _ ht0 ht0)))) (mul_ne m hpr _ _ htm hD) key
theorem fix2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (hcc : x ≠ a) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero)
    (h : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, y))) = some (x, y)) : False := by
  rw [half2 m hpr hB a x y hc ht0 htm h0 hb hcc] at h
  have e' := Option.some.inj h
  have fx : (ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y)) = x := congrArg Prod.fst e'
  have fy : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) = y := congrArg Prod.snd e'
  rw [fx] at fy
  have nXd : X2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X2d m hpr a x y hc hb
  have nLd : L2d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L2d m hpr a x y hc h0 hb hcc
  have ew : (ring (2 * m + 1 + 1)).mul (iv m (X2d m a x y)) (X2d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nXd
  have ej : (ring (2 * m + 1 + 1)).mul (iv m (L2d m a x y)) (L2d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nLd
  generalize iv m (X2d m a x y) = w at fx ew
  generalize iv m (L2d m a x y) = j at fy ej
  have k1 : (ring (2 * m + 1 + 1)).add (X2n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X2d m a x y))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (X2n m a x y) w) ((ring (2 * m + 1 + 1)).neg x)) (X2d m a x y)) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul w (X2d m a x y))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [fx, ew]; lib_ring
  have k3 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (L2n m a x y) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y (L2d m a x y))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) j) x) ((ring (2 * m + 1 + 1)).neg y)) (L2d m a x y)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L2n m a x y) x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul j (L2d m a x y))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [fy, ej]; lib_ring
  unfold cB at hc
  have k2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add (X2n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X2d m a x y))) := by unfold X2n X2d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := k1
  have hy : y = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a)))) := by
    rcases mul_eq_zero m hpr _ _ k2 with e | e
    · exact absurd e (G7LF.sub_ne m _ x (fun e2 => hb e2.symm))
    · calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)))) := by lib_ring
        _ = _ := by rw [e]; lib_ring
  rw [hy] at k3 hc
  have hux : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (L2n m a x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a)))))) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a))))) (L2d m a x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a))))))))) := by unfold L2n L2d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [k3]; lib_ring
  have hqx : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a)))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a)))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg (a)))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul x x)))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  have hu : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ hux with e | e
    · exact absurd e h0
    · exact e
  have hq' : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ hqx with e | e
    · exact absurd e h0
    · exact e
  exact endgame m hpr a x ht0 htm hD hu hq'

theorem fix3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (hcc : x ≠ a) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero)
    (h : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (some (x, y)))) = some (x, y)) : False := by
  rw [half3 m hpr hB a x y hc ht0 htm h0 hb hcc] at h
  have e' := Option.some.inj h
  have fx : (ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y)) = x := congrArg Prod.fst e'
  have fy : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) = y := congrArg Prod.snd e'
  rw [fx] at fy
  have nXd : X3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_X3d m hpr a x y hcc
  have nLd : L3d m a x y ≠ (ring (2 * m + 1 + 1)).zero := nz_L3d m hpr a x y hc h0 hb hcc
  have ew : (ring (2 * m + 1 + 1)).mul (iv m (X3d m a x y)) (X3d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nXd
  have ej : (ring (2 * m + 1 + 1)).mul (iv m (L3d m a x y)) (L3d m a x y) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ nLd
  generalize iv m (X3d m a x y) = w at fx ew
  generalize iv m (L3d m a x y) = j at fy ej
  have k1 : (ring (2 * m + 1 + 1)).add (X3n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X3d m a x y))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (X3n m a x y) w) ((ring (2 * m + 1 + 1)).neg x)) (X3d m a x y)) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul w (X3d m a x y))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [fx, ew]; lib_ring
  have k3 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (L3n m a x y) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y (L3d m a x y))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) j) x) ((ring (2 * m + 1 + 1)).neg y)) (L3d m a x y)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (L3n m a x y) x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul j (L3d m a x y))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [fy, ej]; lib_ring
  unfold cB at hc
  have kA : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (X3n m a x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (X3d m a x y)))) := by unfold X3n X3d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [k1]; lib_ring
  have k4 : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x)) ((ring (2 * m + 1 + 1)).neg y)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (L3n m a x y) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y (L3d m a x y))) := by unfold L3n L3d; lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := k3
  have ny : y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    rw [e] at hc
    have k5 : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul x x)))))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
    rcases mul_eq_zero m hpr _ _ k5 with e5 | e5
    · exact h0 e5
    · rcases mul_eq_zero m hpr _ _ e5 with e6 | e6
      · exact h0 e6
      · exact G7LF.sub_ne m x _ hb e6
  have hy : y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x) := by
    rcases mul_eq_zero m hpr _ _ k4 with e | e
    · exact absurd e ny
    · calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x)) ((ring (2 * m + 1 + 1)).neg y))) := by lib_ring
        _ = _ := by rw [e]; lib_ring
  rw [hy] at hc
  have hqx : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (a)) (x))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul x x)))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  have hq : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ hqx with e | e
    · exact absurd e h0
    · exact e
  have hux : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one))))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [kA, hq]; lib_ring
  have hu : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ hux with e | e
    · exact absurd e h0
    · exact e
  have hq' : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)) (x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ hqx with e | e
    · exact absurd e h0
    · exact e
  exact endgame m hpr a x ht0 htm hD hu hq'

/-- **τ⁶ = id** on {O} ∪ 𝔽_p². -/
theorem tau6 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (P)))))) = P := by
  cases P with
  | none => rw [tO, tT1, tT2 m hpr a ht0 htm, tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm]
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul x x)))
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [h0] at hc ⊢
        rcases yroot m hpr y ((ring (2 * m + 1 + 1)).zero) (((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e]
        · rw [tT1, tT2 m hpr a ht0 htm, tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm, tO]
        · rw [tT5 m hpr a ht0 htm, tO, tT1, tT2 m hpr a ht0 htm, tT3 m hpr a ht0, tT4 m hpr a ht0 htm]
      · by_cases hb : x = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))
        · rw [hb] at hc ⊢
          rcases yroot m hpr y ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e]
          · rw [tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm, tO, tT1, tT2 m hpr a ht0 htm, tT3 m hpr a ht0]
          · rw [tT2 m hpr a ht0 htm, tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm, tO, tT1]
        · by_cases hcc : x = (a)
          · rw [hcc] at hc ⊢
            rcases yroot m hpr y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e] <;> rw [tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm, tO, tT1, tT2 m hpr a ht0 htm]
          · exact chain6 m hpr hB a x y hc ht0 htm h0 hb hcc
    · rw [tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc]

theorem onG_fix6 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)))
    (h : tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (P)) = P ∨ tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) (P))) = P) : onG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) P = 0 := by
  have nB := nzB m hpr a ht0 htm
  have nBC : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ nB ht0
  have nC2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a)) ≠ (ring (2 * m + 1 + 1)).zero := by
    have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a)) = (ring (2 * m + 1 + 1)).mul a a := by lib_ring
    rw [e]; exact mul_ne m hpr _ _ ht0 ht0
  cases P with
  | none =>
    rcases h with h | h
    · rw [tO, tT1] at h; cases h
    · rw [tO, tT1, tT2 m hpr a ht0 htm] at h; cases h
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul x x)))
    · exfalso
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [h0] at hc h
        rcases yroot m hpr y ((ring (2 * m + 1 + 1)).zero) (((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e] at h
        · rcases h with h | h
          · rw [tT1, tT2 m hpr a ht0 htm] at h; exact fst_ne m _ _ ht0 h
          · rw [tT1, tT2 m hpr a ht0 htm, tT3 m hpr a ht0] at h; exact fst_ne m _ _ nB h
        · rcases h with h | h
          · rw [tT5 m hpr a ht0 htm, tO] at h; exact snd_ne m _ _ (fun e' => nB (show (ring (2 * m + 1 + 1)).zero = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) from e').symm) h
          · rw [tT5 m hpr a ht0 htm, tO, tT1] at h; exact fst_ne m _ _ nB h
      · by_cases hb : x = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))
        · rw [hb] at hc h
          rcases yroot m hpr y ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e] at h
          · rcases h with h | h
            · rw [tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm] at h; cases h
            · rw [tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm, tO] at h; exact fst_ne m _ _ (fun e' => nB (show (ring (2 * m + 1 + 1)).zero = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) from e').symm) h
          · rcases h with h | h
            · rw [tT2 m hpr a ht0 htm, tT3 m hpr a ht0] at h; exact snd_ne m _ _ (fun e' => nBC (show (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a) from e').symm) h
            · rw [tT2 m hpr a ht0 htm, tT3 m hpr a ht0, tT4 m hpr a ht0 htm] at h; exact fst_ne m _ _ (fun e' => nB (show (ring (2 * m + 1 + 1)).zero = ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) from e').symm) h
        · by_cases hcc : x = (a)
          · rw [hcc] at hc h
            rcases yroot m hpr y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg (a))) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e] at h <;> rcases h with h | h
            · rw [tT3 m hpr a ht0, tT4 m hpr a ht0 htm] at h; exact fst_ne m _ _ (fun e' => ht0 (show (ring (2 * m + 1 + 1)).zero = a from e').symm) h
            · rw [tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm] at h; cases h
            · rw [tT3 m hpr a ht0, tT4 m hpr a ht0 htm] at h; exact fst_ne m _ _ (fun e' => ht0 (show (ring (2 * m + 1 + 1)).zero = a from e').symm) h
            · rw [tT3 m hpr a ht0, tT4 m hpr a ht0 htm, tT5 m hpr a ht0 htm] at h; cases h
          · rcases h with h | h
            · exact fix2 m hpr hB a x y hc ht0 htm h0 hb hcc hD h
            · exact fix3 m hpr hB a x y hc ht0 htm h0 hb hcc hD h
    · exact onG_off m _ _ x y hc

def cnt6 (a : Zp (2 * m + 1 + 1)) (q : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.2 q.2) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul q.1 q.2))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) q.2)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.1 ((ring (2 * m + 1 + 1)).mul q.1 q.1)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul q.1 q.1))) then 1 else 0

/-- **6 | 1 + #E(𝔽_p)** for the order-6 Tate family, given the large step identities. -/
theorem g6t_of (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hB : Big6 m) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt6 m a) (pL m) = 6 * k := by
  have e : sumK LibInt.intR (onG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) (ptsL m) = 1 + sumK LibInt.intR (cnt6 m a) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, Orbit6.orbit6 (ptsL m) (complete_pts m) (code m) (code_inj m) (tauG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) (tau6 m hpr hB a ht0 htm)
    (onG m ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) (a)) (onG_tau m hpr _ _) (onG_fix6 m hpr hB a ht0 htm hD)⟩

end T6LF

#print axioms T6LF.chain6
#print axioms T6LF.half2
#print axioms T6LF.half3
#print axioms T6LF.nzB
#print axioms T6LF.tT2
#print axioms T6LF.tT3
#print axioms T6LF.tT4
#print axioms T6LF.tT5
#print axioms T6LF.endgame
#print axioms T6LF.fix2
#print axioms T6LF.fix3
#print axioms T6LF.tau6
#print axioms T6LF.onG_fix6
#print axioms T6LF.g6t_of
