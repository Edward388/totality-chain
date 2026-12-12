/-
  lang/ChebPow — T43, cycle 409: order ℓ^e from Φ_ℓ(z^(ℓ^(e−1))) = 0, and the power substitution u = z^M.

    ordpow     ℓ prime, Φ_ℓ(z^(ℓ^e)) = 0, z^N = 1  ⟹  ℓ^(e+1) | N  or  ℓ·1 = 0        (induction on e with z ↦ z^ℓ)
    cheb_pow   z·w = 1  ⟹  z^M · w^M = 1  and  z^M + w^M = C_M(z + w)
    phi_pow    z·w = 1  ⟹  z^(Md) · f_d(C_M(z + w)) = Φ_{2d+1}(z^M)
  So a root of F = f_d ∘ C_M (M = ℓ^(e−1), F the minimal polynomial of 2cos(2π/ℓ^e)) gives an element of order ℓ^e.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ChebKey
import lib.Semi

namespace Cheb

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem ordpow (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) : ∀ e (z : R) (N : Nat),
    geo K (Frobenius.pw K z ((j + 1 + 1) ^ e)) (j + 1 + 1) = K.zero → Frobenius.pw K z N = K.one →
    Dv ((j + 1 + 1) ^ (e + 1)) N ∨ geo K K.one (j + 1 + 1) = K.zero
  | 0, z, N, h, hN => by
    have hk := key K j hpr _ h N (by rw [TwoPower.pwpow, show (j + 1 + 1) ^ 0 * N = N from Nat.one_mul N]; exact hN)
    rcases hk with ⟨r, hr⟩ | h'
    · exact Or.inl ⟨r, by rw [hr]; show r * (j + 1 + 1) = r * (1 * (j + 1 + 1)); rw [Nat.one_mul]⟩
    · exact Or.inr h'
  | e + 1, z, N, h, hN => by
    have hu : Frobenius.pw K (Frobenius.pw K z ((j + 1 + 1) ^ (e + 1))) N = K.one := by
      rw [TwoPower.pwpow, Nat.mul_comm, ← TwoPower.pwpow, hN, TwoPower.pwone]
    rcases key K j hpr _ h N hu with ⟨N1, hN1⟩ | h'
    · have hz' : Frobenius.pw K (Frobenius.pw K z (j + 1 + 1)) N1 = K.one := by
        rw [TwoPower.pwpow, Nat.mul_comm, ← hN1]; exact hN
      have hg : geo K (Frobenius.pw K (Frobenius.pw K z (j + 1 + 1)) ((j + 1 + 1) ^ e)) (j + 1 + 1) = K.zero := by
        rw [TwoPower.pwpow]
        show geo K (Frobenius.pw K z ((j + 1 + 1) * (j + 1 + 1) ^ e)) (j + 1 + 1) = K.zero
        rw [Nat.mul_comm]; exact h
      rcases ordpow j hpr e _ N1 hg hz' with ⟨r, hr⟩ | h''
      · refine Or.inl ⟨r, ?_⟩
        rw [hN1, hr]
        show r * (j + 1 + 1) ^ (e + 1) * (j + 1 + 1) = r * ((j + 1 + 1) ^ (e + 1) * (j + 1 + 1))
        generalize (j + 1 + 1) ^ (e + 1) = X
        lib_nat
      · exact Or.inr h''
    · exact Or.inr h'

theorem cheb_pow (z w : R) (h : K.mul z w = K.one) (M : Nat) :
    K.mul (Frobenius.pw K z M) (Frobenius.pw K w M) = K.one ∧
    K.add (Frobenius.pw K z M) (Frobenius.pw K w M) = C K (K.add z w) M :=
  ⟨by rw [← Frobenius.pw_mul, h, TwoPower.pwone], cheb K z w h M⟩

theorem phi_pow (z w : R) (h : K.mul z w = K.one) (M d : Nat) :
    K.mul (Frobenius.pw K (Frobenius.pw K z M) d) (fd K (C K (K.add z w) M) d) = geo K (Frobenius.pw K z M) (2 * d + 1) := by
  obtain ⟨h1, h2⟩ := cheb_pow K z w h M
  rw [← h2]; exact phi_fd K _ _ h1 d

end Cheb

#print axioms Cheb.ordpow
#print axioms Cheb.cheb_pow
#print axioms Cheb.phi_pow
