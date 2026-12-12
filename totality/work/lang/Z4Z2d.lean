/-
  lang/Z4Z2d — T43, cycle 425: τ_P and σ_a on the eight points of ⟨P, T_a⟩ ≅ Z/4 × Z/2 (y² = x(x + a²)(x + b²)).

    tauP_at, sa_at          evaluation at a point with a known slope
    τ_P:  T_a → R' → T_b → −R' → T_a   (slopes b, a, a, b);   R' = (−ab, ab(b − a))
    σ_a:  P ↔ R', −P ↔ −R', (0, 0) ↔ T_b, O ↔ T_a          (μ = b, −b, −b, b, 0, 0)
    sa_off                  σ_a is the identity off the curve
  Hypotheses: a, b, a ± b ≠ 0, 2 ≠ 0. Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Z4Z2c
import lang.Z4Z2e

namespace Z4Z2d

open FTAChain ZMod YMChain ConicSum G4Gen G4Map Z4Z2 Z4Z2c
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat) (a b : Zp (2 * m + 1 + 1))

def Good : Prop := a ≠ (ring (2 * m + 1 + 1)).zero ∧ b ≠ (ring (2 * m + 1 + 1)).zero ∧ (ring (2 * m + 1 + 1)).add (a) (b) ≠ (ring (2 * m + 1 + 1)).zero ∧ (ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)) ≠ (ring (2 * m + 1 + 1)).zero ∧ (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero

theorem nz_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (u v : Zp (2 * m + 1 + 1)) (hu : u ≠ (ring (2 * m + 1 + 1)).zero) (hv : v ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul u v ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rcases mul_eq_zero m hpr _ _ e with e1 | e1
  · exact hu e1
  · exact hv e1

theorem hXneg (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  have h : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (a) (b)) = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (a) (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) by lib_ring, e]; lib_ring
  rcases mul_eq_zero m hpr _ _ h with e1 | e1
  · exact h2 e1
  · exact hX m a b hpr ha hb e1

theorem tauP_at (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x0 y0 l0 : Zp (2 * m + 1 + 1)) (hc : (ring (2 * m + 1 + 1)).mul y0 y0 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x0 ((ring (2 * m + 1 + 1)).mul x0 x0)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x0 x0))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x0)) (hx : (ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ≠ (ring (2 * m + 1 + 1)).zero)
    (hl : (ring (2 * m + 1 + 1)).mul l0 ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) = (ring (2 * m + 1 + 1)).add y0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) : tauP m a b (some (x0, y0)) = some (txl m a b x0 l0, tyl m a b x0 l0) := by
  rw [tauP_some, ite_pos' _ _ hc, ite_neg' _ _ (fun e => hx (by rw [e]; lib_ring))]
  have ei := iv_mul_self m hpr _ hx
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) = l0 := by
    rw [← hl]; calc _ = (ring (2 * m + 1 + 1)).mul l0 ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) := by lib_ring
      _ = l0 := by rw [ei]; lib_ring
  rw [e]

theorem sa_at (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x0 y0 k0 : Zp (2 * m + 1 + 1)) (hc : (ring (2 * m + 1 + 1)).mul y0 y0 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x0 ((ring (2 * m + 1 + 1)).mul x0 x0)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x0 x0))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x0)) (hx : (ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ≠ (ring (2 * m + 1 + 1)).zero)
    (hk : (ring (2 * m + 1 + 1)).mul k0 ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) = y0) : Z4Z2e.sa m a b (some (x0, y0)) = some (Z4Z2e.sxlE m a b x0 k0, Z4Z2e.sxlyE m a b x0 k0) := by
  rw [Z4Z2e.sa_gen m a b hpr x0 y0 hc hx]
  have ei := iv_mul_self m hpr _ hx
  have e : (ring (2 * m + 1 + 1)).mul y0 (iv m ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) = k0 := by
    rw [← hk]; calc _ = (ring (2 * m + 1 + 1)).mul k0 ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).add x0 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) := by lib_ring
      _ = k0 := by rw [ei]; lib_ring
  rw [e]

theorem tauP_Ta (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : tauP m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)), (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) := by
  rw [tauP_at m a b hpr _ _ (b) (by lib_ring) (fun e => nz_mul m hpr ((ring (2 * m + 1 + 1)).neg (a)) ((ring (2 * m + 1 + 1)).add (a) (b)) (fun e => hg.1 (by rw [show a = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (a)) by lib_ring, e]; lib_ring)) hg.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (a)) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show txl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)); unfold txl; lib_ring
  · show tyl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) (b) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))); unfold tyl; lib_ring

theorem tauP_R (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : tauP m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)), (ring (2 * m + 1 + 1)).zero) := by
  rw [tauP_at m a b hpr _ _ (a) (by lib_ring) (hXneg m a b hpr hg.1 hg.2.1 hg.2.2.2.2) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show txl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (a) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)); unfold txl; lib_ring
  · show tyl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (a) = (ring (2 * m + 1 + 1)).zero; unfold tyl; lib_ring

theorem tauP_Tb (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : tauP m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)), (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) := by
  rw [tauP_at m a b hpr _ _ (a) (by lib_ring) (fun e => nz_mul m hpr ((ring (2 * m + 1 + 1)).neg (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) (fun e => hg.2.1 (by rw [show b = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (b)) by lib_ring, e]; lib_ring)) hg.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show txl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) (a) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)); unfold txl; lib_ring
  · show tyl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) (a) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))); unfold tyl; lib_ring

theorem tauP_mR (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : tauP m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))))) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)), (ring (2 * m + 1 + 1)).zero) := by
  rw [tauP_at m a b hpr _ _ (b) (by lib_ring) (hXneg m a b hpr hg.1 hg.2.1 hg.2.2.2.2) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show txl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)); unfold txl; lib_ring
  · show tyl m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (b) = (ring (2 * m + 1 + 1)).zero; unfold tyl; lib_ring

theorem sa_P (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) := by
  rw [sa_at m a b hpr _ _ (b) (by lib_ring) (fun e => nz_mul m hpr (a) ((ring (2 * m + 1 + 1)).add (a) (b)) hg.1 hg.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).mul (a) (b)) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)); unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).mul (a) (b)) (b) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))); unfold Z4Z2e.sxlyE; lib_ring

theorem sa_R (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) = some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) := by
  rw [sa_at m a b hpr _ _ ((ring (2 * m + 1 + 1)).neg (b)) (by lib_ring) (fun e => nz_mul m hpr (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) hg.1 hg.2.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg (b)) = (ring (2 * m + 1 + 1)).mul (a) (b); unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg (b)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)); unfold Z4Z2e.sxlyE; lib_ring

theorem sa_mP (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) := by
  rw [sa_at m a b hpr _ _ ((ring (2 * m + 1 + 1)).neg (b)) (by lib_ring) (fun e => nz_mul m hpr (a) ((ring (2 * m + 1 + 1)).add (a) (b)) hg.1 hg.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).neg (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)); unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).neg (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))); unfold Z4Z2e.sxlyE; lib_ring

theorem sa_mR (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))))) = some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) := by
  rw [sa_at m a b hpr _ _ (b) (by lib_ring) (fun e => nz_mul m hpr (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) hg.1 hg.2.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (b) = (ring (2 * m + 1 + 1)).mul (a) (b); unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))); unfold Z4Z2e.sxlyE; lib_ring

theorem sa_T0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)), (ring (2 * m + 1 + 1)).zero) := by
  rw [sa_at m a b hpr _ _ ((ring (2 * m + 1 + 1)).zero) (by lib_ring) (fun e => nz_mul m hpr (a) (a) hg.1 hg.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) (a) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)); unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).zero; unfold Z4Z2e.sxlyE; lib_ring

theorem sa_Tb (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : Z4Z2e.sa m a b (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)), (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) := by
  rw [sa_at m a b hpr _ _ ((ring (2 * m + 1 + 1)).zero) (by lib_ring) (fun e => nz_mul m hpr ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add (a) (b)) hg.2.2.2.1 hg.2.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) by lib_ring, e])) (by lib_ring)]
  apply congrArg some; apply Prod.ext
  · show Z4Z2e.sxlE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).zero; unfold Z4Z2e.sxlE; lib_ring
  · show Z4Z2e.sxlyE m a b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).zero; unfold Z4Z2e.sxlyE; lib_ring

theorem sa_off (x y : Zp (2 * m + 1 + 1)) (hc : ¬ ((ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x))) : Z4Z2e.sa m a b (some (x, y)) = some (x, y) := by
  unfold Z4Z2e.sa FullTwo.ta FullTwo.TT
  show FullTwo.ush m _ (G5Two.tau m _ _ (some ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))), y))) = _
  rw [G5Two.tau_off m _ _ _ y (fun h => hc (by
    have h' := (FullTwo.c2_shift m _ _ _ _ _ (FullTwo.hpa m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) x y).mpr h
    unfold G5Two.c2 at h'
    rw [h']; lib_ring))]
  show some ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))), y) = some (x, y)
  exact FullTwo.pt m _ _ _ _ (by lib_ring) rfl

theorem sig_R (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) : G5Two.tau m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) (some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) = some ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))) := by
  have hx : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hX m a b hpr hg.1 hg.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) by lib_ring, e]; lib_ring)
  rw [G5Two.tau_gen m _ _ _ _ (by unfold G5Two.c2; lib_ring) hx]
  have ei := iv_mul_self m hpr _ hx
  apply congrArg some; apply Prod.ext
  · show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))
    calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) := by lib_ring
      _ = _ := by rw [ei]; lib_ring
  · show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))))) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))))
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) := by lib_ring
      _ = _ := by rw [ei]; lib_ring

end Z4Z2d

#print axioms Z4Z2d.nz_mul
#print axioms Z4Z2d.hXneg
#print axioms Z4Z2d.tauP_at
#print axioms Z4Z2d.sa_at
#print axioms Z4Z2d.tauP_Ta
#print axioms Z4Z2d.tauP_R
#print axioms Z4Z2d.tauP_Tb
#print axioms Z4Z2d.tauP_mR
#print axioms Z4Z2d.sa_P
#print axioms Z4Z2d.sa_R
#print axioms Z4Z2d.sa_mP
#print axioms Z4Z2d.sa_mR
#print axioms Z4Z2d.sa_T0
#print axioms Z4Z2d.sa_Tb
#print axioms Z4Z2d.sa_off
#print axioms Z4Z2d.sig_R
