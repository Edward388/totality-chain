/-
  lang/CubicDiagonal — T43, cycle 253: the diagonal cubic hypersurfaces x₁³ + … + x_k³ = c in every dimension.

  N_0(c) = [c = 0], N_{k+1}(c) = Σ_a N(a) N_k(c − a) (N(a) = #{x³ = a} = 1 + χ(a) + χ̄(a)), so N_k(c) = #{x₁³ + … + x_k³ = c}.
  For every k:  N_k(c) = A_k + B_k χ̄(c) + B'_k χ(c)  (c ≠ 0),  N_k(0) = C_k, with
      A_{k+1} = (p − 1)A_k − B_k − B'_k + C_k,   B_{k+1} = B'_k J + C_k − A_k,   B'_{k+1} = B_k J̄ + C_k − A_k,
      C_{k+1} = (p − 1)(A_k + B_k + B'_k) + C_k,     A_0 = B_0 = B'_0 = 0, C_0 = 1.
      diagonal      the closed recursion for all k (Weil's diagonal hypersurfaces of degree 3, all dimensions)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CubicThreefold

namespace CubicDiagonal

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic CubicSextic CubicDup CubicCyclo CubicSix CubicTwistCount CubicSurface CubicThreefold
open LibRing (castZ castN)

variable (n : Nat)

def Nk (w : Zp (6 * n + 5 + 1)) : Nat → Zp (6 * n + 5 + 1) → Int × Int
  | 0, c => delta (Cyclo3.cyc3 LibInt.intR) c (ring (6 * n + 5 + 1)).zero
  | k + 1, c => sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (Nk w k ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n)

theorem R1c (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cconj (J n w))) := by
  have scale : ∀ F : Zp (6 * n + 5 + 1) → Int × Int, sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => F ((ring (6 * n + 5 + 1)).mul c t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr F c hc).symm
  have hct : ∀ t, (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c t)) = (ring (6 * n + 5 + 1)).mul c (om1 n t) := fun t => by unfold om1; lib_ring
  have hcc := chi_cb n hpr w hw1 hw3 c hc
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  rw [scale]
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w (om1 n t))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (cb n w (om1 n t)))))
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (cb n w (om1 n t))))) (fun t => by
    rw [hct]; unfold g3; rw [chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring)]
  rw [sumK_add, sumK_add, hp, hp, hp, refl1 n (cb n w), SB, hcc, SAB n hpr w hw1 hw3, SBB n hpr w hw1 hw3,
    show (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = chi3 n w c by
      calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) (chi3 n w c) := by unfold cb; lib_ring
        _ = chi3 n w c := by rw [hcc]; lib_ring]
  lib_ring

theorem R2c (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (J n w)) := by
  have scale : ∀ F : Zp (6 * n + 5 + 1) → Int × Int, sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => F ((ring (6 * n + 5 + 1)).mul c t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr F c hc).symm
  have hct : ∀ t, (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c t)) = (ring (6 * n + 5 + 1)).mul c (om1 n t) := fun t => by unfold om1; lib_ring
  have hcc := chi_cb n hpr w hw1 hw3 c hc
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  rw [scale]
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w (om1 n t))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t)))))
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (chi3 n w (om1 n t))))) (fun t => by
    rw [hct]; unfold g3; rw [chi3_mul n hpr w hw1 hw3, chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring)]
  rw [sumK_add, sumK_add, hp, hp, hp, refl1 n (chi3 n w), SA, show sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t))) (LL n) = J n w from rfl,
    SBA n hpr w hw1 hw3, show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w c) = cb n w c from rfl, show (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (chi3 n w c) = (Cyclo3.cyc3 LibInt.intR).one by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm]; exact hcc]
  lib_ring

theorem R1z (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have cbcb : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a) = chi3 n w a := fun a => by
    by_cases ha : a = (ring (6 * n + 5 + 1)).zero
    · rw [ha]; unfold cb; rw [chi3_zero]; rfl
    · calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a)) (chi3 n w a) := by unfold cb; lib_ring
        _ = chi3 n w a := by rw [chi_cb n hpr w hw1 hw3 a ha]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) (chi3 n w a)) (fun a => by
    rw [(chi_neg n hpr w hw1 hw3 a).2]; unfold g3
    rw [show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (chi3 n w a)) (cb n w a)) (cb n w a) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a)) by lib_ring, cbcb a]), sumK_add, sumK_add, SB, SA, chicb_sum n hpr w hw1 hw3]; lib_ring

theorem R2z (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w a) (cb n w a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) (fun a => by
    rw [(chi_neg n hpr w hw1 hw3 a).1]; unfold g3 cb; lib_ring), sumK_add, sumK_add, SB, SA, chicb_sum n hpr w hw1 hw3]; lib_ring

/-- **One step of the recursion.** -/
theorem step (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (k : Nat) (A B B' Cc : Int × Int)
    (hne : ∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nk n w k c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B (cb n w c))) ((Cyclo3.cyc3 LibInt.intR).mul B' (chi3 n w c)))
    (h0 : Nk n w k (ring (6 * n + 5 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nk n w (k + 1) c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add
        ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) A) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add B B'))) Cc)
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul B' (J n w)) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) (cb n w c)))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul B (cconj (J n w))) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) (chi3 n w c))) ∧
    Nk n w (k + 1) (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A B) B')) Cc := by
  have split : ∀ c a, Nk n w k ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))))) ((Cyclo3.cyc3 LibInt.intR).mul B' (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a c) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) := fun c a => by
    by_cases ha : a = c
    · rw [ha, show (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg c) = (ring (6 * n + 5 + 1)).zero by lib_ring, h0]; unfold cb delta; rw [ite_pos' _ _ rfl, chi3_zero]
      show Cc = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero))) ((Cyclo3.cyc3 LibInt.intR).mul B' (Cyclo3.cyc3 LibInt.intR).zero)) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))); lib_ring
    · have h1 : (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a) ≠ (ring (6 * n + 5 + 1)).zero := fun e => ha (by calc a = (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) := by lib_ring
                                                                    _ = c := by rw [e]; lib_ring)
      rw [hne _ h1]; unfold delta; rw [ite_neg' _ _ ha]; lib_ring
  have gen : ∀ c, Nk n w (k + 1) c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) (g3 n w) (LL n)) A)
      ((Cyclo3.cyc3 LibInt.intR).mul B (sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n))))
      ((Cyclo3.cyc3 LibInt.intR).mul B' (sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n))))
      ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w c) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) := fun c => by
    show sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (Nk n w k ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = _
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [split c a])]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) A) ((Cyclo3.cyc3 LibInt.intR).mul B ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))))))
        ((Cyclo3.cyc3 LibInt.intR).mul B' ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a c) (g3 n w a)) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))) (fun a => by lib_ring)]
    rw [sumK_add, sumK_add, sumK_add, hq, hp, hp, hq, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (g3 n w) c]
  constructor
  · intro c hc
    rw [gen c, g3_sum n hpr w hw1 hw3, R1c n hpr w hw1 hw3 c hc, R2c n hpr w hw1 hw3 c hc]
    unfold g3; lib_ring
  · rw [gen (ring (6 * n + 5 + 1)).zero, g3_sum n hpr w hw1 hw3, R1z n hpr w hw1 hw3, R2z n hpr w hw1 hw3]
    have g0 : g3 n w (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).one := by unfold g3 cb; rw [chi3_zero]; show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).zero) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero) = _; lib_ring
    rw [g0]; lib_ring

/-- (A_k, B_k, B'_k, C_k). -/
def Sq (w : Zp (6 * n + 5 + 1)) : Nat → (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  | 0 => ((Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).one)
  | k + 1 =>
    let A := (Sq w k).1
    let B := (Sq w k).2.1
    let B' := (Sq w k).2.2.1
    let Cc := (Sq w k).2.2.2
    ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) A) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add B B'))) Cc,
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul B' (J n w)) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)),
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul B (cconj (J n w))) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)),
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A B) B')) Cc)

/-- **Diagonal cubic hypersurfaces in every dimension**: #{x₁³ + … + x_k³ = c} = A_k + B_k χ̄(c) + B'_k χ(c) for c ≠ 0, = C_k for c = 0. -/
theorem diagonal (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : ∀ k : Nat,
    (∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nk n w k c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Sq n w k).1 ((Cyclo3.cyc3 LibInt.intR).mul (Sq n w k).2.1 (cb n w c))) ((Cyclo3.cyc3 LibInt.intR).mul (Sq n w k).2.2.1 (chi3 n w c))) ∧
    Nk n w k (ring (6 * n + 5 + 1)).zero = (Sq n w k).2.2.2
  | 0 => by
    constructor
    · intro c hc
      show delta (Cyclo3.cyc3 LibInt.intR) c (ring (6 * n + 5 + 1)).zero = _
      unfold delta; rw [ite_neg' _ _ hc]; show (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).zero ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _)) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _); lib_ring
    · show delta (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).one
      unfold delta; exact ite_pos' _ _ rfl
  | k + 1 => by
    have ih := diagonal hpr w hw1 hw3 k
    exact step n hpr w hw1 hw3 k _ _ _ _ ih.1 ih.2

/-! ## diagonal cubic forms with coefficients -/

theorem scale' (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) (F : Zp (6 * n + 5 + 1) → Int × Int) : sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => F ((ring (6 * n + 5 + 1)).mul c t)) (LL n) :=
  (CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr F c hc).symm
theorem hct' (c t : Zp (6 * n + 5 + 1)) : (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c t)) = (ring (6 * n + 5 + 1)).mul c (om1 n t) := by unfold om1; lib_ring

def Nf (w : Zp (6 * n + 5 + 1)) : List (Zp (6 * n + 5 + 1)) → Zp (6 * n + 5 + 1) → Int × Int
  | [], c => delta (Cyclo3.cyc3 LibInt.intR) c (ring (6 * n + 5 + 1)).zero
  | a :: as, c => sumK (Cyclo3.cyc3 LibInt.intR) (fun x => Nf w as ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul a (cube n x))))) (LL n)

/-- the weight #{a x³ = u} = 1 + χ̄(a)χ(u) + χ(a)χ̄(u). -/
def wt (w a u : Zp (6 * n + 5 + 1)) : Int × Int := (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w u))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w u))

theorem conv_a (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) (ha : a ≠ (ring (6 * n + 5 + 1)).zero) (F : Zp (6 * n + 5 + 1) → Int × Int) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun x => F ((ring (6 * n + 5 + 1)).mul a (cube n x))) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (F u)) (LL n) := by
  rw [FermatCubic.step2 n hpr w hw1 hw3 (fun v => F ((ring (6 * n + 5 + 1)).mul a v))]
  have hi := CharSumGen.iv_mul (6 * n + 4) hpr a ha
  rw [← FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) ((ring (6 * n + 5 + 1)).mul a) ((ring (6 * n + 5 + 1)).mul (CharSumGen.iv (6 * n + 4) a))
    (fun x => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, hi]; lib_ring) (fun y => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, (ring (6 * n + 5 + 1)).mul_comm a, hi]; lib_ring) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (F u))]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun v => by
    show (Cyclo3.cyc3 LibInt.intR).mul (g3 n w v) (F ((ring (6 * n + 5 + 1)).mul a v)) = (Cyclo3.cyc3 LibInt.intR).mul (wt n w a ((ring (6 * n + 5 + 1)).mul a v)) (F ((ring (6 * n + 5 + 1)).mul a v))
    unfold wt g3
    rw [chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]
    have h1 := chi_cb n hpr w hw1 hw3 a ha
    rw [show (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w v)) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a)) (chi3 n w v) by lib_ring,
      show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w v)) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a)) (cb n w v) by lib_ring, h1]; lib_ring) _

theorem P1 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
  rw [scale' n hpr c hc]; rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (cb n w (om1 n t)))) (fun t => by
    rw [hct' n, chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring), hp, chi_cb n hpr w hw1 hw3 c hc, SAB n hpr w hw1 hw3]; lib_ring
theorem P2 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cconj (J n w)) := by
  rw [scale' n hpr c hc]; rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (cb n w (om1 n t)))) (fun t => by
    rw [hct' n, cb_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring), hp, SBB n hpr w hw1 hw3,
    show (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = chi3 n w c by
      calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) (chi3 n w c) := by unfold cb; lib_ring
        _ = chi3 n w c := by rw [chi_cb n hpr w hw1 hw3 c hc]; lib_ring]
theorem P3 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (J n w) := by
  rw [scale' n hpr c hc]; rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t)))) (fun t => by
    rw [hct' n, chi3_mul n hpr w hw1 hw3, chi3_mul n hpr w hw1 hw3]; lib_ring), hp]; rfl
theorem P4 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
  rw [scale' n hpr c hc]; rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (chi3 n w (om1 n t)))) (fun t => by
    rw [hct' n, chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring), hp, chi_cb n hpr w hw1 hw3 c hc, SBA n hpr w hw1 hw3]; lib_ring

theorem shift0 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero ∧ sumK (Cyclo3.cyc3 LibInt.intR) (fun u => cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
  have r : ∀ G : Zp (6 * n + 5 + 1) → Int × Int, sumK (Cyclo3.cyc3 LibInt.intR) (fun u => G ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) G (LL n) := fun G =>
    FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (fun u => (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)) (fun u => (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)) (fun x => by lib_ring) (fun y => by lib_ring) G
  exact ⟨(r (chi3 n w)).trans (chi3_sum n hpr w hw1 hw3), (r (cb n w)).trans (cb_sum n hpr w hw1 hw3)⟩

theorem wt_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) : sumK (Cyclo3.cyc3 LibInt.intR) (wt n w a) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := by
  unfold wt
  have T1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := JacobiSum.sum_one n _
  rw [sumK_add, sumK_add, T1, hp, hp, show sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero from chi3_sum n hpr w hw1 hw3, cb_sum n hpr w hw1 hw3]
  lib_ring

theorem cbcb (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (u : Zp (6 * n + 5 + 1)) : (Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (cb n w u) = chi3 n w u := by
  by_cases hu : u = (ring (6 * n + 5 + 1)).zero
  · rw [hu]; unfold cb; rw [chi3_zero]; rfl
  · calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (cb n w u) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w u)) (chi3 n w u) := by unfold cb; lib_ring
      _ = chi3 n w u := by rw [chi_cb n hpr w hw1 hw3 u hu]; lib_ring

theorem Z0 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) ∧
    sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) := by
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have CC := chicb_sum n hpr w hw1 hw3
  constructor
  · rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun u => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w u) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w u)))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w u))) (fun u => by
      rw [(chi_neg n hpr w hw1 hw3 u).2]; unfold wt; rw [show (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w u))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w u))) (cb n w u)
        = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w u) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w u)))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (cb n w u))) by lib_ring, cbcb n hpr w hw1 hw3])]
    rw [sumK_add, sumK_add, hp, hp, SB, CC, SA]; lib_ring
  · rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun u => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w u) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w u))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w u)))) (fun u => by
      rw [(chi_neg n hpr w hw1 hw3 u).1]; unfold wt cb; lib_ring)]
    rw [sumK_add, sumK_add, hp, hp, SB, CC, SA]; lib_ring

theorem step_f (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) (ha : a ≠ (ring (6 * n + 5 + 1)).zero) (as : List (Zp (6 * n + 5 + 1))) (A B B' Cc : Int × Int)
    (hne : ∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nf n w as c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B (cb n w c))) ((Cyclo3.cyc3 LibInt.intR).mul B' (chi3 n w c)))
    (h0 : Nf n w as (ring (6 * n + 5 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nf n w (a :: as) c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add
        ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) A) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) B) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) B')))) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul B' (cb n w a)) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))) (cb n w c)))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul B (chi3 n w a)) (cconj (J n w))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))) (chi3 n w c))) ∧
    Nf n w (a :: as) (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) A)
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one))) B))
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one))) B')) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)) := by
  have split : ∀ c u, Nf n w as ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))))) ((Cyclo3.cyc3 LibInt.intR).mul B' (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) u c) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) := fun c u => by
    by_cases hu : u = c
    · rw [hu, show (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg c) = (ring (6 * n + 5 + 1)).zero by lib_ring, h0]; unfold cb delta; rw [ite_pos' _ _ rfl, chi3_zero]
      show Cc = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add A ((Cyclo3.cyc3 LibInt.intR).mul B ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero))) ((Cyclo3.cyc3 LibInt.intR).mul B' (Cyclo3.cyc3 LibInt.intR).zero)) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))); lib_ring
    · have h1 : (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u) ≠ (ring (6 * n + 5 + 1)).zero := fun e => hu (by calc u = (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) := by lib_ring
                                                                    _ = c := by rw [e]; lib_ring)
      rw [hne _ h1]; unfold delta; rw [ite_neg' _ _ hu]; lib_ring
  have gen : ∀ c, Nf n w (a :: as) c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) (wt n w a) (LL n)) A)
      ((Cyclo3.cyc3 LibInt.intR).mul B (sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n))))
      ((Cyclo3.cyc3 LibInt.intR).mul B' (sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n))))
      ((Cyclo3.cyc3 LibInt.intR).mul (wt n w a c) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))) := fun c => by
    show sumK (Cyclo3.cyc3 LibInt.intR) (fun x => Nf n w as ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul a (cube n x))))) (LL n) = _
    rw [conv_a n hpr w hw1 hw3 a ha (fun u => Nf n w as ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun u => by rw [split c u])]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun u => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) A) ((Cyclo3.cyc3 LibInt.intR).mul B ((Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))))))
        ((Cyclo3.cyc3 LibInt.intR).mul B' ((Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) u c) (wt n w a u)) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))) (fun u => by lib_ring)]
    rw [sumK_add, sumK_add, sumK_add, hq, hp, hp, hq, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (wt n w a) c]
  constructor
  · intro c hc
    have e1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (cb n w a)) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w c)) (cconj (J n w))) := by
      unfold wt
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun u => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))) (fun u => by lib_ring),
        sumK_add, sumK_add, hp, hp, (shift0 n hpr w hw1 hw3 c).2, P1 n hpr w hw1 hw3 c hc, P2 n hpr w hw1 hw3 c hc]; lib_ring
    have e2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun u => (Cyclo3.cyc3 LibInt.intR).mul (wt n w a u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w c)) (J n w)) ((Cyclo3.cyc3 LibInt.intR).neg (chi3 n w a)) := by
      unfold wt
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun u => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w u) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg u)))))) (fun u => by lib_ring),
        sumK_add, sumK_add, hp, hp, (shift0 n hpr w hw1 hw3 c).1, P3 n hpr w hw1 hw3 c hc, P4 n hpr w hw1 hw3 c hc]; lib_ring
    rw [gen c, wt_sum n hpr w hw1 hw3, e1, e2]; unfold wt; lib_ring
  · rw [gen (ring (6 * n + 5 + 1)).zero, wt_sum n hpr w hw1 hw3, (Z0 n hpr w hw1 hw3 a).1, (Z0 n hpr w hw1 hw3 a).2]
    have w0 : wt n w a (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).one := by unfold wt cb; rw [chi3_zero]; show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).mul _ (Cyclo3.cyc3 LibInt.intR).zero)) ((Cyclo3.cyc3 LibInt.intR).mul _ ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero)) = _; lib_ring
    rw [w0]; lib_ring

/-- (A, B, B', C) along a coefficient list. -/
def Sf (w : Zp (6 * n + 5 + 1)) : List (Zp (6 * n + 5 + 1)) → (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  | [] => ((Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).zero, (Cyclo3.cyc3 LibInt.intR).one)
  | a :: as =>
    let A := (Sf w as).1
    let B := (Sf w as).2.1
    let B' := (Sf w as).2.2.1
    let Cc := (Sf w as).2.2.2
    ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) A) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) B) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) B')))) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)),
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul B' (cb n w a)) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))),
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul B (chi3 n w a)) (cconj (J n w))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A))),
     (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) A) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one))) B))
       ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one))) B')) ((Cyclo3.cyc3 LibInt.intR).add Cc ((Cyclo3.cyc3 LibInt.intR).neg A)))

/-- **Every diagonal cubic form Σ a_i x_i³ over 𝔽_p** (a_i ≠ 0). -/
theorem diag_form (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : ∀ as : List (Zp (6 * n + 5 + 1)), (∀ a, memL a as → a ≠ (ring (6 * n + 5 + 1)).zero) →
    (∀ c, c ≠ (ring (6 * n + 5 + 1)).zero → Nf n w as c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Sf n w as).1 ((Cyclo3.cyc3 LibInt.intR).mul (Sf n w as).2.1 (cb n w c))) ((Cyclo3.cyc3 LibInt.intR).mul (Sf n w as).2.2.1 (chi3 n w c))) ∧
    Nf n w as (ring (6 * n + 5 + 1)).zero = (Sf n w as).2.2.2
  | [], _ => by
    constructor
    · intro c hc
      show delta (Cyclo3.cyc3 LibInt.intR) c (ring (6 * n + 5 + 1)).zero = _
      unfold delta; rw [ite_neg' _ _ hc]; show (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).zero ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _)) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _); lib_ring
    · show delta (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).one
      unfold delta; exact ite_pos' _ _ rfl
  | a :: as, h => by
    have ih := diag_form hpr w hw1 hw3 as (fun b hb => h b (Or.inr hb))
    exact step_f n hpr w hw1 hw3 a (h a (Or.inl rfl)) as _ _ _ _ ih.1 ih.2

end CubicDiagonal
#print axioms CubicDiagonal.R1c
#print axioms CubicDiagonal.R2c
#print axioms CubicDiagonal.R1z
#print axioms CubicDiagonal.R2z
#print axioms CubicDiagonal.step
#print axioms CubicDiagonal.diagonal
#print axioms CubicDiagonal.scale'
#print axioms CubicDiagonal.hct'
#print axioms CubicDiagonal.conv_a
#print axioms CubicDiagonal.P1
#print axioms CubicDiagonal.P2
#print axioms CubicDiagonal.P3
#print axioms CubicDiagonal.P4
#print axioms CubicDiagonal.shift0
#print axioms CubicDiagonal.wt_sum
#print axioms CubicDiagonal.cbcb
#print axioms CubicDiagonal.Z0
#print axioms CubicDiagonal.step_f
#print axioms CubicDiagonal.diag_form
