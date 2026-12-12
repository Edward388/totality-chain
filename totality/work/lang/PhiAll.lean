/-
  lang/PhiAll — T43, cycle 490: **Dirichlet for 1 mod N: for every N ≥ 1 there are primes p ≡ 1 (mod N) beyond every bound.**

  rad: every N ≥ 1 divides (Π Q)^k for a list Q of distinct primes (strong induction through a bound: N = M·s with s the least
  prime of N, M < N; s is appended to Q unless it already divides Π Q). Then PhiPow.inf_pp with n = Π Q (or Q = [2] for N = 1).
    mul_pow', dv_mul_mul    (ab)^k = a^k b^k;  a | b, c | d ⇒ ac | bd
    rad_bound, rad          ∀ N ≥ 1 ∃ Q k, Good Q ∧ N | (Π Q)^k
    inf_one_mod             ∀ N B ∃ prime p + 1 > B with N + 1 | p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiPow
import lang.StrongMult1

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv InfSplit

theorem mul_pow' (a b : Nat) : ∀ k, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    show (a * b) ^ k * (a * b) = a ^ k * a * (b ^ k * b)
    rw [mul_pow' a b k]; generalize a ^ k = P; generalize b ^ k = Q; lib_nat

theorem dv_mul_mul (a b c d : Nat) (h1 : Dv a b) (h2 : Dv c d) : Dv (a * c) (b * d) := by
  obtain ⟨q, hq⟩ := h1; obtain ⟨q', hq'⟩ := h2
  exact ⟨q * q', by rw [hq, hq']; lib_nat⟩

theorem one_pow' : ∀ k, 1 ^ k = 1
  | 0 => rfl
  | k + 1 => (Nat.mul_one _).trans (one_pow' k)

theorem rad_bound : ∀ B N, N + 1 ≤ B → ∃ Q k, Good Q ∧ Dv (N + 1) (pr Q ^ k)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | B + 1, 0, _ => ⟨[], 0, trivial, ⟨1, rfl⟩⟩
  | B + 1, N'' + 1, hB => by
    obtain ⟨s, hsN, hsmin⟩ := lp_exists N''
    have hspr := lp_prime _ s hsN hsmin
    obtain ⟨M, hM⟩ := hsN
    -- M ≥ 1 and M + 1 ≤ N'' + 2
    have hM1 : 1 ≤ M := by
      match M, hM with
      | 0, hM => rw [Nat.zero_mul] at hM; exact Nat.noConfusion hM
      | M + 1, _ => exact Nat.le_add_left 1 M
    obtain ⟨M', hM'⟩ := le_dest2 1 M hM1
    have hlt : M' + 1 + 1 ≤ B + 1 := by
      have h2 : (M' + 1) * 2 ≤ N'' + 1 + 1 := by
        rw [hM, ← hM']; exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 s)
      have h3 : M' + 1 + 1 ≤ (M' + 1) * 2 := Nat.le_trans (Nat.le_add_right (M' + 1 + 1) M') (Nat.le_of_eq (by lib_nat))
      exact Nat.le_trans h3 (Nat.le_trans h2 hB)
    obtain ⟨Q, k, hQ, hdv⟩ := rad_bound B M' (Nat.le_of_succ_le_succ hlt)
    rw [hM'] at hdv
    rcases dv_dec (s + 1) (pr Q) with hs | hs
    · refine ⟨Q, k + 1, hQ, ?_⟩
      rw [hM]
      exact dv_mul_mul _ _ _ _ hdv hs
    · refine ⟨s :: Q, k + 1, ⟨hspr, hs, hQ⟩, ?_⟩
      rw [hM]
      show Dv (M * (s + 1 + 1)) ((pr Q * (s + 1 + 1)) ^ k * (pr Q * (s + 1 + 1)))
      rw [mul_pow']
      obtain ⟨u, hu⟩ := dv_mul_mul _ _ _ _ hdv (dv_refl (s + 1 + 1))
      refine ⟨u * ((s + 1 + 1) ^ k * pr Q), ?_⟩
      have e : pr Q ^ k * (s + 1 + 1) ^ k * (pr Q * (s + 1 + 1)) = (pr Q ^ k * (s + 1 + 1)) * ((s + 1 + 1) ^ k * pr Q) := by
        generalize pr Q ^ k = P; generalize (s + 1 + 1) ^ k = S; generalize pr Q = R; lib_nat
      rw [e, hu]; generalize (s + 1 + 1) ^ k = S; generalize pr Q = R; lib_nat

theorem rad (N : Nat) : ∃ Q k, Good Q ∧ Dv (N + 1) (pr Q ^ k) := rad_bound (N + 1) N (Nat.le_refl _)

theorem inf_one_mod (N B : Nat) :
    ∃ p, (∀ k, Dv k (p + 1) → k = 1 ∨ k = p + 1) ∧ B < p + 1 ∧ Dv (N + 1) p := by
  obtain ⟨Q, k, hQ, hdv⟩ := rad N
  match Q, hQ, hdv with
  | [], _, hdv =>
    obtain ⟨p, hp, hB, _⟩ := inf_pp 0 [] ⟨StrongMult1.two_prime, fun h => dv_one_absurd 0 h, trivial⟩ 0 B
    have hN : N + 1 = 1 := by
      obtain ⟨q, hq⟩ := hdv
      obtain ⟨c, hc⟩ := dv_le (N + 1) 0 ⟨q, (one_pow' k).symm.trans hq⟩
      match N, c, hc with
      | 0, _, _ => rfl
      | N + 1, c, hc => exact absurd (show N + 1 + 1 + c = 0 + 1 by exact hc) (fun h => two_add_ne_one N c h)
    exact ⟨p, hp, hB, ⟨p, by rw [hN, Nat.mul_one]⟩⟩
  | j :: L, hQ, hdv =>
    obtain ⟨p, hp, hB, hd⟩ := inf_pp j L hQ k B
    exact ⟨p, hp, hB, dv_trans _ _ _ hdv (dv_trans _ _ _ ⟨pr (j :: L), Nat.mul_comm _ _⟩ hd)⟩

end PhiSq

#print axioms PhiSq.mul_pow'
#print axioms PhiSq.dv_mul_mul
#print axioms PhiSq.one_pow'
#print axioms PhiSq.rad_bound
#print axioms PhiSq.rad
#print axioms PhiSq.inf_one_mod
