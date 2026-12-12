/-
  lang/T5Count — T43, cycle 374: G5 for the whole order-5 Tate family — 5 | #E(𝔽_p) for E(t, t): y² + (1 − t)xy − ty = x³ − tx²,
  t ≠ 0, p odd, t² − 11t − 1 ≠ 0 (this family contains 11a at t = 1; lang/G4Count is the special case), modulo the
  fixed-point lemma lang/T5Fix (Kamiak).

    chain5        τ⁵P = P for P ∈ E with x ∉ {0, t} (the step identities of lang/T5LF glued by G7LF.glue)
    tau5          τ⁵ = id on {O} ∪ 𝔽_p²; torsion cycle O → (0, 0) → (t, t²) → (t, 0) → (0, t) → O
    onG_fix5      no fixed points on E ∪ {O}, given Fix5
    g5t_of        1 + #{(x, y) ∈ 𝔽_p² on E(t, t)} = 5k
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.T5LF
import lang.Orbit5

namespace T5LF

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map G7Tate1 Pairs Orbit5
open G7LF (tauG tauG_some tauG_gen tauG_off glue onG onG_on onG_off onG_tau fst_ne snd_ne yroot tO tT1 sub_ne)
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

/-- the statement of lang/T5Fix.fixed5. -/
def Fix5 : Prop := ∀ (a x y : Zp (2 * m + 1 + 1)), cB m (a) (a) x y → x ≠ (ring (2 * m + 1 + 1)).zero → tx7 m (a) (a) x y = x → ty7 m (a) (a) x y = y →
    (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero → a ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero → False

theorem chain5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) (hc : cB m (a) (a) x y) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : x ≠ a) : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, y)))))) = some (x, y) := by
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
  have xj5 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).one := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) = (ring (2 * m + 1 + 1)).mul (iv m x) x := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := ix
  have e0 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = y := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring
  have c0 : cB m (a) (a) x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x) := by rw [e0]; exact hc
  have g0 := glue m hpr (a) (a) (x) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) c0 h0 xj0 (step0x m hpr a x y hc h0 n_X1d) (step0l m hpr a x y hc n_L1d h0 n_X1n) xj1
  have g1 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X1n m a x y) (iv m (X1d m a x y))) ((ring (2 * m + 1 + 1)).mul (L1n m a x y) (iv m (L1d m a x y))) ((ring (2 * m + 1 + 1)).mul (X1d m a x y) (iv m (X1n m a x y))) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) g0.2 nx1 xj1 (step1x m hpr a x y hc n_L1d n_X1n) (step1l m hpr a x y hc n_L2d n_L1d n_X2n) xj2
  have g2 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X2n m a x y) (iv m (X2d m a x y))) ((ring (2 * m + 1 + 1)).mul (L2n m a x y) (iv m (L2d m a x y))) ((ring (2 * m + 1 + 1)).mul (X2d m a x y) (iv m (X2n m a x y))) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) g1.2 nx2 xj2 (step2x m hpr a x y hc n_L2d n_X2n n_X3d) (step2l m hpr a x y hc n_L3d n_L2d n_X3n) xj3
  have g3 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X3n m a x y) (iv m (X3d m a x y))) ((ring (2 * m + 1 + 1)).mul (L3n m a x y) (iv m (L3d m a x y))) ((ring (2 * m + 1 + 1)).mul (X3d m a x y) (iv m (X3n m a x y))) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) g2.2 nx3 xj3 (step3x m hpr a x y hc n_L3d n_X3n n_X4d) (step3l m hpr a x y hc n_L4d n_L3d n_X4n) xj4
  have g4 := glue m hpr (a) (a) ((ring (2 * m + 1 + 1)).mul (X4n m a x y) (iv m (X4d m a x y))) ((ring (2 * m + 1 + 1)).mul (L4n m a x y) (iv m (L4d m a x y))) ((ring (2 * m + 1 + 1)).mul (X4d m a x y) (iv m (X4n m a x y))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) (iv m (x))) g3.2 nx4 xj4 (step4x m hpr a x y hc n_L4d n_X4n) (step4l m hpr a x y hc h0) xj5
  have key : tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (some (x, (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) x)))))) = some ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one))) := by
    rw [g0.1, g1.1, g2.1, g3.1, g4.1]
  rw [e0] at key
  rw [key]
  exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one) = x by lib_ring) (show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) = y by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (iv m (x))) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
      _ = y := by rw [ix]; lib_ring))

theorem tT2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) :
    tauG m (a) (a) (some ((a), (ring (2 * m + 1 + 1)).mul (a) (a))) = some ((a), (ring (2 * m + 1 + 1)).zero) := by
  rw [tauG_gen m _ _ _ _ (by unfold cB; lib_ring) ht0]
  have hl : (ring (2 * m + 1 + 1)).mul (iv m a) a = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ ht0
  unfold tx7 ty7
  generalize iv m a = l at hl
  have e1 : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).mul l l)) = a := by
    calc _ = (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l a) ((ring (2 * m + 1 + 1)).mul l a)) := by lib_ring
      _ = a := by rw [hl]; lib_ring
  rw [e1]
  exact congrArg some (Prod.ext rfl (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a a) l) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a))) a)) a = (ring (2 * m + 1 + 1)).zero by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul l a)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a))) a)) a := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hl]; lib_ring))

theorem tT3 (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) :
    tauG m (a) (a) (some ((a), (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (a)) := by
  rw [tauG_gen m _ _ _ _ (by unfold cB; lib_ring) ht0]
  unfold tx7 ty7
  exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m a))) = (ring (2 * m + 1 + 1)).zero by lib_ring)
    (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (iv m a)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a))) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m a)))))) a = a by lib_ring))

theorem tT4 (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) : tauG m (a) (a) (some ((ring (2 * m + 1 + 1)).zero, (a))) = none := by
  rw [tauG_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) by lib_ring), ite_pos' _ _ rfl, ite_neg' _ _ ht0]

/-- **τ⁵ = id** on {O} ∪ 𝔽_p² for E(t, t). -/
theorem tau5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (tauG m (a) (a) (P))))) = P := by
  cases P with
  | none => rw [tO, tT1, tT2 m hpr a ht0, tT3 m a ht0, tT4 m a ht0]
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) y)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul x x)))
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [h0] at hc ⊢
        rcases yroot m hpr y (ring (2 * m + 1 + 1)).zero (a) (by
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))))) := by lib_ring
            _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e]
        · rw [tT1, tT2 m hpr a ht0, tT3 m a ht0, tT4 m a ht0, tO]
        · rw [tT4 m a ht0, tO, tT1, tT2 m hpr a ht0, tT3 m a ht0]
      · by_cases hb : x = (a)
        · rw [hb] at hc ⊢
          rcases yroot m hpr y (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (a) (a)) (by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a)))))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e | e <;> rw [e]
          · rw [tT3 m a ht0, tT4 m a ht0, tO, tT1, tT2 m hpr a ht0]
          · rw [tT2 m hpr a ht0, tT3 m a ht0, tT4 m a ht0, tO, tT1]
        · exact chain5 m hpr a x y hc ht0 h0 hb
    · rw [tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc, tauG_off m _ _ x y hc]

theorem onG_fix5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hF : Fix5 m) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero)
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
        · rw [tauG_gen m _ _ x y hc h0] at h
          have e' := Option.some.inj h
          exact hF a x y hc h0 (congrArg Prod.fst e') (congrArg Prod.snd e') h2 ht0 hD
    · exact onG_off m _ _ x y hc

def cnt5 (a : Zp (2 * m + 1 + 1)) (q : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.2 q.2) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul q.1 q.2))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) q.2)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.1 ((ring (2 * m + 1 + 1)).mul q.1 q.1)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul q.1 q.1))) then 1 else 0

/-- **5 | 1 + #E(t, t)(𝔽_p)**, given the fixed-point lemma. -/
theorem g5t_of (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hF : Fix5 m) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
    (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt5 m a) (pL m) = 5 * k := by
  have e : sumK LibInt.intR (onG m (a) (a)) (ptsL m) = 1 + sumK LibInt.intR (cnt5 m a) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onG m (a) (a)) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, Orbit5.orbit5 (ptsL m) (complete_pts m) (code m) (code_inj m) (tauG m (a) (a)) (tau5 m hpr a ht0)
    (onG m (a) (a)) (onG_tau m hpr _ _) (onG_fix5 m hpr hF a ht0 h2 hD)⟩

end T5LF

#print axioms T5LF.chain5
#print axioms T5LF.tT2
#print axioms T5LF.tT3
#print axioms T5LF.tT4
#print axioms T5LF.tau5
#print axioms T5LF.onG_fix5
#print axioms T5LF.g5t_of
