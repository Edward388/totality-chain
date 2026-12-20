/-
  lib/acc/AccMixedBX.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): the static bounds of the
  layered circuit glOf when the layer primes differ. If kd and every listed prime are at most K, every layer prime
  kAt R ps kd l is at most K (kAt_le), so AllKle (K + 1) holds (allKle_glOf) and, since Eb, dE and depth (8B(k+1)) are
  monotone in k (eb_mono_k, dE_mono_k), the bounds bdOf E satisfy BX X with
  X = Eb K t E · (depth 5 + depth (8 B (K + 1)) + 1) (bx_glOf_m). The product seed count is at most Q^G when every
  layer list has at most Q entries (prodN_le).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedSize

namespace LibAccMixedBX
open LibMod LibAccAmpDepth LibAccLayerC LibAccGateDeg LibAccLucasB LibAccLayerDeg LibAccLayerNormP LibAccMajFinal
  LibAccToLCGL LibAccPrimeList LibAccB3Cube LibAccShortGL LibAccClosedBound LibAccMixedSize LibAccProdBad
  LibAccMixedField LibAccTopMajC LibAccFqLayer LibAccGoodSeed LibAccTimedSlots LibAccToLC LibAccGoodMajor LibAccDepthSeed

theorem pp_mono {p q : Nat} (h : p ≤ q) : ∀ j, pp p j ≤ pp q j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul h (pp_mono h j)

theorem dE_mono_k {k K : Nat} (h : k ≤ K) : ∀ i, dE k i ≤ dE K i
  | 0 => Nat.le_refl 0
  | i + 1 => Nat.add_le_add (dE_mono_k h i) (Nat.mul_le_mul h (pp_mono (Nat.succ_le_succ h) i))

theorem maxN_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') : maxN a b ≤ maxN a' b' :=
  maxN_le (Nat.le_trans ha (le_maxL _ _)) (Nat.le_trans hb (le_maxR _ _))

theorem eb_mono_k {k K : Nat} (h : k ≤ K) (t E : Nat) : Eb k t E ≤ Eb K t E :=
  maxN_mono (Nat.mul_le_mul_left t h) (maxN_mono (dE_mono_k h E) (Nat.le_refl 1))

theorem kAt_le (R : Nat) (ps : List Nat) (kd K : Nat) (hkd : kd ≤ K) (hps : ∀ i, i < R → nthD ps i ≤ K) :
    ∀ l, kAt R ps kd l ≤ K
  | 0 => hkd
  | l + 1 => by
    show (match Nat.blt (md (R + 1) l) R with | true => nthD ps (md (R + 1) l) | false => kd) ≤ K
    cases h : Nat.blt (md (R + 1) l) R with
    | true => exact hps _ (Nat.le_of_ble_eq_true h)
    | false => exact hkd

section
variable (S : List Slot) (R : Nat) (ps : List Nat) (kd K B t E : Nat) (hkd : kd ≤ K)
  (hps : ∀ i, i < R → nthD ps i ≤ K)
include hkd hps

theorem allKle_glOf : ∀ L, AllKle (K + 1) (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => ⟨Nat.succ_le_succ (kAt_le R ps kd K hkd hps (L + 1)), allKle_glOf L⟩

theorem bx_glOf_m : ∀ L (σ : List (List (List Nat))), BX (Eb K t E * (depth 5 + depth (8 * B * (K + 1)) + 1))
    (layT (glOf S R ps kd B t L) σ) (bdOf E (glOf S R ps kd B t L))
  | 0, _ => trivial
  | L + 1, σ => by
    have hk := kAt_le R ps kd K hkd hps (L + 1)
    have hE := eb_mono_k hk t E
    have h8 : depth (8 * B * (kAt R ps kd (L + 1) + 1)) ≤ depth (8 * B * (K + 1)) :=
      depth_mono (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk))
    refine ⟨?_, ?_, bx_glOf_m L (tlS σ)⟩
    · show Eb (kAt R ps kd (L + 1)) t E ≤ _
      exact Nat.le_trans hE (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)))
    · show depth (5 * BP B (kAt R ps kd (L + 1)) t E) ≤ _
      exact Nat.le_trans (depth_BP B _ t E) (Nat.mul_le_mul hE (Nat.add_le_add_right (Nat.add_le_add_left h8 _) 1))

end

/-- the product seed count. -/
theorem prodN_le (Fs : Nat → List (List (List Nat))) (Q : Nat) : ∀ Gl : GL,
    (∀ k, cntL (Fs k) ≤ Q) → prodN (vecsOf Fs Gl) ≤ Q ^ Gl.length
  | [], _ => Nat.le_refl 1
  | (_, k, _, _) :: Gl, h => by
    show cntL (Fs k) * prodN (vecsOf Fs Gl) ≤ Q ^ Gl.length * Q
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (prodN_le Fs Q Gl h) (h k)

end LibAccMixedBX

#print axioms LibAccMixedBX.pp_mono
#print axioms LibAccMixedBX.dE_mono_k
#print axioms LibAccMixedBX.maxN_mono
#print axioms LibAccMixedBX.eb_mono_k
#print axioms LibAccMixedBX.kAt_le
#print axioms LibAccMixedBX.allKle_glOf
#print axioms LibAccMixedBX.bx_glOf_m
#print axioms LibAccMixedBX.prodN_le
