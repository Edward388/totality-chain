/-
  lang/ChebRootPow — T43, cycle 410: a root of F = f_d ∘ C_M in 𝔽_q, M = ℓ^e (F(2cos(2π/ℓ^(e+1))) = 0).

  q = 2m + 3 prime, ℓ = j + 2 = 2d + 1 prime, F(x) = 0 in 𝔽_q  ⟹  ℓ^(e+1) | q − 1, ℓ^(e+1) | q + 1, or ℓ·1 = 0 in 𝔽_q.
    rootp_sq, rootp_nsq, rootp   as ChebRoot with u = z^M (ChebPow.phi_pow) and ChebPow.ordpow in place of key
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ChebRoot
import lang.ChebPow

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

theorem rootp_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d e : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) (C (ring (2 * m + 1 + 1)) x ((j + 1 + 1) ^ e)) d = (ring (2 * m + 1 + 1)).zero)
    (s : Zp (2 * m + 1 + 1)) (hs : (ring (2 * m + 1 + 1)).mul s s = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) :
    Dv ((j + 1 + 1) ^ (e + 1)) (2 * m + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  obtain ⟨u, hu⟩ : ∃ u : Zp (2 * m + 1 + 1), u = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x s) i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Zp (2 * m + 1 + 1), v = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg s)) i := ⟨_, rfl⟩
  have huv : (ring (2 * m + 1 + 1)).mul u v = (ring (2 * m + 1 + 1)).one := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul s s)))) (ring (2 * m + 1 + 1)).zero := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by rw [hs]; lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
  have hsum : (ring (2 * m + 1 + 1)).add u v = x := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  have hp := phi_pow (ring (2 * m + 1 + 1)) u v huv ((j + 1 + 1) ^ e) d
  rw [hsum, hf, ← hjd] at hp
  have hg : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) u ((j + 1 + 1) ^ e)) (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by rw [← hp]; lib_ring
  have hu0 : u ≠ (ring (2 * m + 1 + 1)).zero := fun e => one_ne m (by rw [← huv, e]; lib_ring)
  have hferm : Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (ring (2 * m + 1 + 1)).mul u ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u) ((ring (2 * m + 1 + 1)).neg u) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  exact ordpow (ring (2 * m + 1 + 1)) j hl e u _ hg hferm

theorem rootp_nsq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d e : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) (C (ring (2 * m + 1 + 1)) x ((j + 1 + 1) ^ e)) d = (ring (2 * m + 1 + 1)).zero)
    (hn : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) :
    Dv ((j + 1 + 1) ^ (e + 1)) (2 * m + 1 + 1 + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  generalize hDD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = DD at hn
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  have hzw : (Fq2.G2 (2 * m + 1) DD).mul ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (Fq2.G2 (2 * m + 1) DD).one := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).neg i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul x i)) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hsum : (Fq2.G2 (2 * m + 1) DD).add ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (x, (ring (2 * m + 1 + 1)).zero) := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i) = x
      calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).neg i) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hp := phi_pow (Fq2.G2 (2 * m + 1) DD) _ _ hzw ((j + 1 + 1) ^ e) d
  rw [hsum, (C_hom m DD x ((j + 1 + 1) ^ e)).1, fd_hom m DD _ d, hf, ← hjd, show (((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) = (Fq2.G2 (2 * m + 1) DD).zero from rfl,
    DetChain.mul_zero] at hp
  have hq := Fq2.pw_p1 (2 * m + 1) DD (m + 1) hpr rfl hn ((ring (2 * m + 1 + 1)).mul x i, i)
  have hN : Frobenius.pw (Fq2.G2 (2 * m + 1) DD) ((ring (2 * m + 1 + 1)).mul x i, i) (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) DD).one := by
    rw [hq]
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · rfl
  rcases ordpow (Fq2.G2 (2 * m + 1) DD) j hl e _ _ hp.symm hN with h | h
  · exact Or.inl h
  · rw [geo_one_hom] at h
    exact Or.inr (congrArg Prod.fst h)

/-- **A root of f_d in 𝔽_q** (q = 2m + 3, ℓ = 2d + 1 prime): ℓ | q − 1, ℓ | q + 1, or ℓ·1 = 0 in 𝔽_q. -/
theorem rootp (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d e : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) (C (ring (2 * m + 1 + 1)) x ((j + 1 + 1) ^ e)) d = (ring (2 * m + 1 + 1)).zero) :
    Dv ((j + 1 + 1) ^ (e + 1)) (2 * m + 1 + 1) ∨ Dv ((j + 1 + 1) ^ (e + 1)) (2 * m + 1 + 1 + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  by_cases hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero
  · rcases rootp_sq m hpr j d e hl hjd h2 x hf (ring (2 * m + 1 + 1)).zero (by rw [hD]; lib_ring) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases Euler.euler_pm m hpr _ hD with h | h
    · obtain ⟨s, hs⟩ := EulerHard.euler_hard m hpr _ h
      rcases rootp_sq m hpr j d e hl hjd h2 x hf s hs with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rcases rootp_nsq m hpr j d e hl hjd h2 x hf h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')

end Cheb

#print axioms Cheb.rootp_sq
#print axioms Cheb.rootp_nsq
#print axioms Cheb.rootp
