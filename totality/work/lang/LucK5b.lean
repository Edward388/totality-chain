/-
  lang/LucK5b — T43, cycle 522: Euler's criterion in ℕ form and the conjugation x^r = x̄ in 𝔽_r[i] for r ≡ 3 (mod 4).

    euler_nat    ℓ = 2m′ + 3 prime, ℓ ∤ r ⇒ r^(m′+1) = qℓ + 1 or r^(m′+1) + 1 = qℓ
    c_mul_e, c_pw_e, c_nsm_e    the embedding a ↦ (a, 0) into Cyclo4.cyc4
    conj_r       r = 4e + 3 prime: (a, b)^r = (a, −b) in 𝔽_r[i]
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucK5a
import lang.Cyclo4
import lang.Euler
import lang.Cyclo2l
import lang.ChebCong
import lang.ChebNat

namespace Cheb

open FTAChain ZMod

theorem euler_nat (m' r : Nat) (hpr : ∀ d, Dv d (2 * m' + 1 + 1 + 1) → d = 1 ∨ d = 2 * m' + 1 + 1 + 1)
    (hr : Dv (2 * m' + 1 + 1 + 1) r → False) :
    (∃ q, r ^ (m' + 1) = q * (2 * m' + 1 + 1 + 1) + 1) ∨ (∃ q, r ^ (m' + 1) + 1 = q * (2 * m' + 1 + 1 + 1)) := by
  have hx : emb (ring (2 * m' + 1 + 1)) r ≠ (ring (2 * m' + 1 + 1)).zero := fun e => hr (dv_of_emb _ _ e)
  obtain ⟨q, ρ, hq, hρ⟩ := Order.divmod (2 * m' + 1 + 1) (r ^ (m' + 1))
  have he : emb (ring (2 * m' + 1 + 1)) (r ^ (m' + 1)) = mk (2 * m' + 1 + 1) ρ := by
    rw [hq, emb_add, emb_mul, emb_self, ← emb_mk]
    show (ring (2 * m' + 1 + 1)).add ((ring (2 * m' + 1 + 1)).mul _ (ring (2 * m' + 1 + 1)).zero) _ = _
    lib_ring
  rw [Cyclo2l.emb_pow] at he
  have hval : (mk (2 * m' + 1 + 1) ρ).val = ρ := md_small _ ρ hρ
  rcases Euler.euler_pm m' hpr _ hx with h | h
  · rw [h] at he
    have h1 : ρ = 1 := by
      rw [← hval, ← he]; exact md_small _ 1 (Nat.succ_le_succ (Nat.le_add_left 1 _))
    exact Or.inl ⟨q, by rw [hq, h1]⟩
  · rw [h] at he
    have h1 : ρ = 2 * m' + 1 + 1 := by
      rw [← hval, ← he]
      show md (2 * m' + 1 + 1) ((2 * m' + 1 + 1) * md (2 * m' + 1 + 1) 1) = _
      rw [md_small _ 1 (Nat.succ_le_succ (Nat.le_add_left 1 _)), Nat.mul_one]
      exact md_small _ _ (Nat.lt_succ_self _)
    exact Or.inr ⟨q + 1, by rw [hq, h1]; lib_nat⟩

variable {R : Type} (K : DetChain.CRing R)

theorem c_mul_e (a b : R) : (Cyclo4.cyc4 K).mul (a, K.zero) (b, K.zero) = (K.mul a b, K.zero) := by
  apply Prod.ext
  · show K.add (K.mul a b) (K.neg (K.mul K.zero K.zero)) = K.mul a b; lib_ring
  · show K.add (K.mul a K.zero) (K.mul K.zero b) = K.zero; lib_ring

theorem c_pw_e (a : R) : ∀ n, Frobenius.pw (Cyclo4.cyc4 K) (a, K.zero) n = (Frobenius.pw K a n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Cyclo4.cyc4 K).mul (Frobenius.pw (Cyclo4.cyc4 K) (a, K.zero) n) (a, K.zero) = _
    rw [c_pw_e a n, c_mul_e]; rfl

theorem c_nsm_e (a : R) : ∀ n, Frobenius.nsm (Cyclo4.cyc4 K) n (a, K.zero) = (Frobenius.nsm K n a, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Cyclo4.cyc4 K).add (Frobenius.nsm (Cyclo4.cyc4 K) n (a, K.zero)) (a, K.zero) = _
    rw [c_nsm_e a n]
    exact Prod.ext rfl (show K.add K.zero K.zero = K.zero by lib_ring)

variable (e : Nat)

local notation "𝔽" => ring (2 * (2 * e) + 1 + 1)
local notation "𝔾" => Cyclo4.cyc4 (ring (2 * (2 * e) + 1 + 1))

theorem conj_r (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (a b : Zp (2 * (2 * e) + 1 + 1)) :
    Frobenius.pw 𝔾 (a, b) (2 * (2 * e) + 1 + 1 + 1) = (a, (𝔽).neg b) := by
  have hp : Frobenius.nsm 𝔾 (2 * (2 * e) + 1 + 1 + 1) (𝔾).one = (𝔾).zero := by
    show Frobenius.nsm _ _ ((𝔽).one, (𝔽).zero) = _
    rw [c_nsm_e, char_p]; rfl
  have hab : ((a, b) : Zp (2 * (2 * e) + 1 + 1) × Zp (2 * (2 * e) + 1 + 1)) =
      (𝔾).add (a, (𝔽).zero) ((𝔾).mul ((𝔽).zero, (𝔽).one) (b, (𝔽).zero)) := by
    apply Prod.ext
    · show a = (𝔽).add a ((𝔽).add ((𝔽).mul (𝔽).zero b) ((𝔽).neg ((𝔽).mul (𝔽).one (𝔽).zero))); lib_ring
    · show b = (𝔽).add (𝔽).zero ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).mul (𝔽).one b)); lib_ring
  have hii : (𝔾).mul ((𝔽).zero, (𝔽).one) ((𝔽).zero, (𝔽).one) = (𝔾).neg (𝔾).one := by
    apply Prod.ext
    · show (𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).neg ((𝔽).mul (𝔽).one (𝔽).one)) = (𝔽).neg (𝔽).one; lib_ring
    · show (𝔽).add ((𝔽).mul (𝔽).zero (𝔽).one) ((𝔽).mul (𝔽).one (𝔽).zero) = (𝔽).neg (𝔽).zero; lib_ring
  have hir : Frobenius.pw 𝔾 ((𝔽).zero, (𝔽).one) (2 * (2 * e) + 1 + 1 + 1) = (𝔾).neg ((𝔽).zero, (𝔽).one) := by
    have ex : 2 * (2 * e) + 1 + 1 + 1 = 2 * (2 * e + 1) + 1 := by lib_nat
    rw [ex]
    show (𝔾).mul (Frobenius.pw 𝔾 _ (2 * (2 * e + 1))) _ = _
    rw [← TwoPower.pwpow]
    have h2 : Frobenius.pw 𝔾 ((𝔽).zero, (𝔽).one) 2 = (𝔾).neg (𝔾).one := by
      rw [← hii]; show (𝔾).mul ((𝔾).mul (𝔾).one _) _ = _; lib_ring
    rw [h2, pw_m1 𝔾 e]; lib_ring
  rw [hab, Frobenius.frob_add _ (2 * (2 * e) + 1) hpr hp, Frobenius.pw_mul, c_pw_e, c_pw_e, ZMod.fermat _ hpr, ZMod.fermat _ hpr, hir]
  apply Prod.ext
  · show (𝔽).add a ((𝔽).add ((𝔽).mul ((𝔽).neg (𝔽).zero) b) ((𝔽).neg ((𝔽).mul ((𝔽).neg (𝔽).one) (𝔽).zero))) = a; lib_ring
  · show (𝔽).add (𝔽).zero ((𝔽).add ((𝔽).mul ((𝔽).neg (𝔽).zero) (𝔽).zero) ((𝔽).mul ((𝔽).neg (𝔽).one) b)) = (𝔽).neg b; lib_ring

end Cheb

#print axioms Cheb.euler_nat
#print axioms Cheb.c_mul_e
#print axioms Cheb.c_pw_e
#print axioms Cheb.c_nsm_e
#print axioms Cheb.conj_r
