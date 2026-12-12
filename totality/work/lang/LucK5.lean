/-
  lang/LucK5 — T43, cycle 523: **K5′** — for ℓ ≡ 3 (mod 4) and a prime r ≡ 3 (mod 4), r ≠ ℓ, n + i is never a root of
  ψ_ℓ = f_d in 𝔽_r[i]. So no prime r ≡ 3 (mod 4) divides both A and B in ψ_ℓ(n + i) = A + Bi.

  d = (ℓ − 1)/2 is odd; Euler gives r^d ≡ ±1 (mod ℓ), so x^(r^d) = x (LucK5a.root_fix); but x^r = x̄ (LucK5b.conj_r) and d is odd,
  so x^(r^d) = x̄ = (n̄, −1), forcing 1 = −1 in 𝔽_r.
    conj_iter, k5
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucK5b
import lang.Fp2Sqrt

namespace Cheb

open FTAChain ZMod

variable (e : Nat)

local notation "𝔽" => ring (2 * (2 * e) + 1 + 1)
local notation "𝔾" => Cyclo4.cyc4 (ring (2 * (2 * e) + 1 + 1))

theorem conj_iter (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1) (a b : Zp (2 * (2 * e) + 1 + 1)) :
    ∀ k, Frobenius.pw 𝔾 (a, b) ((2 * (2 * e) + 1 + 1 + 1) ^ (2 * k)) = (a, b) ∧
      Frobenius.pw 𝔾 (a, b) ((2 * (2 * e) + 1 + 1 + 1) ^ (2 * k + 1)) = (a, (𝔽).neg b)
  | 0 => ⟨by show (𝔾).mul (𝔾).one (a, b) = (a, b); lib_ring,
      by show Frobenius.pw 𝔾 (a, b) (1 * (2 * (2 * e) + 1 + 1 + 1)) = _; rw [Nat.one_mul]; exact conj_r e hpr a b⟩
  | k + 1 => by
    obtain ⟨_, h1⟩ := conj_iter hpr a b k
    have e0 : Frobenius.pw 𝔾 (a, b) ((2 * (2 * e) + 1 + 1 + 1) ^ (2 * (k + 1))) = (a, b) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
      show Frobenius.pw 𝔾 (a, b) ((2 * (2 * e) + 1 + 1 + 1) ^ (2 * k + 1) * (2 * (2 * e) + 1 + 1 + 1)) = _
      rw [← TwoPower.pwpow, h1, conj_r e hpr]
      exact Prod.ext rfl (show (𝔽).neg ((𝔽).neg b) = b by lib_ring)
    refine ⟨e0, ?_⟩
    show Frobenius.pw 𝔾 (a, b) ((2 * (2 * e) + 1 + 1 + 1) ^ (2 * (k + 1)) * (2 * (2 * e) + 1 + 1 + 1)) = _
    rw [← TwoPower.pwpow, e0, conj_r e hpr]

theorem k5 (c : Nat) (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1)
    (hlr : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * (2 * e) + 1 + 1 + 1) → False) (n : Zp (2 * (2 * e) + 1 + 1))
    (hf : fd 𝔾 (n, (𝔽).one) (2 * c + 1) = (𝔾).zero) : False := by
  have hp : Frobenius.nsm 𝔾 (2 * (2 * e) + 1 + 1 + 1) (𝔾).one = (𝔾).zero := by
    show Frobenius.nsm _ _ ((𝔽).one, (𝔽).zero) = _
    rw [c_nsm_e, char_p]; rfl
  have hk := euler_nat (2 * c) (2 * (2 * e) + 1 + 1 + 1) hl hlr
  rw [show 2 * (2 * c) + 1 + 1 + 1 = 2 * (2 * c + 1) + 1 by lib_nat, show 2 * c + 1 = 2 * c + 1 from rfl] at hk
  have hfix := root_fix 𝔾 (2 * (2 * e) + 1) (2 * c + 1) (2 * e + 1) hpr (by lib_nat) hp (n, (𝔽).one) hf (2 * c + 1) hk
  rw [(conj_iter e hpr n (𝔽).one c).2] at hfix
  have h1 : (𝔽).neg (𝔽).one = (𝔽).one := congrArg Prod.snd hfix
  apply Fp2Sqrt.two_ne (2 * e)
  calc (𝔽).add (𝔽).one (𝔽).one = (𝔽).add (𝔽).one ((𝔽).neg (𝔽).one) := by rw [h1]
    _ = (𝔽).zero := by lib_ring

end Cheb

#print axioms Cheb.conj_iter
#print axioms Cheb.k5
