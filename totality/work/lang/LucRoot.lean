/-
  lang/LucRoot — T43, cycle 493: x = z + 1/z in the torus of 𝔽_r or 𝔽_r[√D] (extracted from ChebRoot for the Lucas route).

  r = 2m + 3 prime, x ∈ 𝔽_r, D = x² − 4.
    tor_sq      D = s² in 𝔽_r  ⟹  ∃ u v ∈ 𝔽_r, uv = 1, u + v = x, u^(r−1) = 1
    tor_nsq     D^((r−1)/2) = −1  ⟹  ∃ z w ∈ 𝔽_r[√D], zw = 1, z + w = (x, 0), z^(r+1) = 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ChebRoot

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem tor_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h2 : (𝔽).add (𝔽).one (𝔽).one ≠ (𝔽).zero) (x s : Zp (2 * m + 1 + 1))
    (hs : (𝔽).mul s s = (𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one)))) :
    ∃ u v : Zp (2 * m + 1 + 1), (𝔽).mul u v = (𝔽).one ∧ (𝔽).add u v = x ∧ Frobenius.pw (𝔽) u (2 * m + 1 + 1) = (𝔽).one := by
  have ei : (𝔽).mul (iv m ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).add (𝔽).one (𝔽).one) = (𝔽).one := iv_mul_self m hpr _ h2
  generalize iv m ((𝔽).add (𝔽).one (𝔽).one) = i at ei
  refine ⟨(𝔽).mul ((𝔽).add x s) i, (𝔽).mul ((𝔽).add x ((𝔽).neg s)) i, ?_, ?_, ?_⟩
  · calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul i i) ((𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul s s)))) (𝔽).zero := by lib_ring
      _ = (𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by rw [hs]; lib_ring
      _ = (𝔽).one := by rw [ei]; lib_ring
  · calc _ = (𝔽).mul x ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  · have huv : (𝔽).mul ((𝔽).mul ((𝔽).add x s) i) ((𝔽).mul ((𝔽).add x ((𝔽).neg s)) i) = (𝔽).one := by
      calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul i i) ((𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul s s)))) (𝔽).zero := by lib_ring
        _ = (𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by rw [hs]; lib_ring
        _ = (𝔽).one := by rw [ei]; lib_ring
    generalize (𝔽).mul ((𝔽).add x s) i = u at huv ⊢
    generalize (𝔽).mul ((𝔽).add x ((𝔽).neg s)) i = v at huv
    have hu0 : u ≠ (𝔽).zero := fun e => one_ne m (by rw [← huv, e]; lib_ring)
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (𝔽).mul u ((𝔽).add (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) ((𝔽).neg (𝔽).one)) = (𝔽).zero := by
      calc _ = (𝔽).add ((𝔽).mul (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) u) ((𝔽).neg u) := by lib_ring
        _ = (𝔽).zero := by rw [show (𝔽).mul (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (𝔽).add ((𝔽).add (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) ((𝔽).neg (𝔽).one)) (𝔽).one := by lib_ring
        _ = (𝔽).one := by rw [e]; lib_ring

theorem tor_nsq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h2 : (𝔽).add (𝔽).one (𝔽).one ≠ (𝔽).zero) (x DD : Zp (2 * m + 1 + 1))
    (hDD : (𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one))) = DD)
    (hn : Frobenius.pw (𝔽) DD (m + 1) = (𝔽).neg (𝔽).one) :
    ∃ z w : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1), (Fq2.G2 (2 * m + 1) DD).mul z w = (Fq2.G2 (2 * m + 1) DD).one ∧
      (Fq2.G2 (2 * m + 1) DD).add z w = (x, (𝔽).zero) ∧
      Frobenius.pw (Fq2.G2 (2 * m + 1) DD) z (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) DD).one := by
  have ei : (𝔽).mul (iv m ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).add (𝔽).one (𝔽).one) = (𝔽).one := iv_mul_self m hpr _ h2
  generalize iv m ((𝔽).add (𝔽).one (𝔽).one) = i at ei
  refine ⟨((𝔽).mul x i, i), ((𝔽).mul x i, (𝔽).neg i), ?_, ?_, ?_⟩
  · apply Prod.ext
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).mul x i)) ((𝔽).mul DD ((𝔽).mul i ((𝔽).neg i))) = (𝔽).one
      rw [← hDD]
      calc _ = (𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
        _ = (𝔽).one := by rw [ei]; lib_ring
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).neg i)) ((𝔽).mul i ((𝔽).mul x i)) = (𝔽).zero
      lib_ring
  · apply Prod.ext
    · show (𝔽).add ((𝔽).mul x i) ((𝔽).mul x i) = x
      calc _ = (𝔽).mul x ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (𝔽).add i ((𝔽).neg i) = (𝔽).zero
      lib_ring
  · rw [Fq2.pw_p1 (2 * m + 1) DD (m + 1) hpr rfl hn ((𝔽).mul x i, i)]
    apply Prod.ext
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).mul x i)) ((𝔽).neg ((𝔽).mul DD ((𝔽).mul i i))) = (𝔽).one
      rw [← hDD]
      calc _ = (𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
        _ = (𝔽).one := by rw [ei]; lib_ring
    · rfl

end Cheb

#print axioms Cheb.tor_sq
#print axioms Cheb.tor_nsq
