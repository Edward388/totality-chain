/-
  lib/Fermat.lean — T46 shared library, cycle 19: Fermat's little theorem over 𝔽_p.

  p = k + 1 prime (LibZp.Prime1 k), in the ring LibMod.znR k:
    absorb          C(n+1, j+1)·(j+1) = (n+1)·C(n, j)
    C_self          C(n, n) = 1
    prime_dvd_C     0 < j < p ⇒ p ∣ C(p, j)
    castN_val       (castN (znR k) m).val = md p m
    frob_one        (y + 1)^p = y^p + 1
    fermat          x^p = x for all x
    fermat_unit     x ≠ 0 ⇒ x^(p−1) = 1
  Binomial theorem (lib/Binom), Gauss (lib/Gcd), field (lib/ZpField).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom
import lib.ZpField
import lib.Order
import lib.Vieta3

namespace LibFermat
open DetChain LibRing LibSum LibBinom LibMod LibZp

/-! ## Binomial coefficients -/

theorem C_one (n : Nat) : C (n + 1) 1 = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show C (n + 1) 0 + C (n + 1) 1 = n + 1 + 1; rw [C_zero_right, ih]; lib_nat

theorem absorb : ∀ n j, C (n + 1) (j + 1) * (j + 1) = (n + 1) * C n j
  | 0, 0 => rfl
  | 0, j + 1 => by
    show (C 0 (j + 1) + C 0 (j + 1 + 1)) * (j + 1 + 1) = (0 + 1) * C 0 (j + 1)
    show (0 + 0) * (j + 1 + 1) = (0 + 1) * 0
    lib_nat
  | n + 1, 0 => by
    show C (n + 1 + 1) 1 * 1 = (n + 1 + 1) * C (n + 1) 0
    rw [C_one, C_zero_right]
  | n + 1, j + 1 => by
    show (C (n + 1) (j + 1) + C (n + 1) (j + 1 + 1)) * (j + 1 + 1) = (n + 1 + 1) * C (n + 1) (j + 1)
    have h1 := absorb n j
    have h2 := absorb n (j + 1)
    have p1 : C (n + 1) (j + 1) = C n j + C n (j + 1) := rfl
    calc (C (n + 1) (j + 1) + C (n + 1) (j + 1 + 1)) * (j + 1 + 1)
        = C (n + 1) (j + 1) * (j + 1) + C (n + 1) (j + 1) + C (n + 1) (j + 1 + 1) * (j + 1 + 1) := by lib_nat
      _ = (n + 1) * C n j + C (n + 1) (j + 1) + (n + 1) * C n (j + 1) := by rw [h1, h2]
      _ = (n + 1) * (C n j + C n (j + 1)) + C (n + 1) (j + 1) := by lib_nat
      _ = (n + 1 + 1) * C (n + 1) (j + 1) := by rw [← p1]; lib_nat

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n + 1 => by
    show C n n + C n (n + 1) = 1
    rw [C_self n, show C n (n + 1) = 0 from C_gt n 0]

variable (k : Nat)

/-- 0 < j < p ⇒ p ∣ C(p, j). -/
theorem prime_dvd_C (hp : Prime1 k) (j : Nat) (hj : j < k) : k + 1 ∣ C (k + 1) (j + 1) := by
  apply LibGcd.gauss (n := j + 1)
  · intro d d1 d2
    cases hp d d1 with
    | inl h => exact h
    | inr h =>
      rw [h] at d2
      have := LibOrd.le_of_dvd' (Nat.succ_le_succ (Nat.zero_le j)) d2
      exact absurd (Nat.lt_of_le_of_lt this (Nat.succ_le_succ hj)) (Nat.lt_irrefl _)
  · exact ⟨C k j, absorb k j⟩

/-! ## Inside 𝔽_p -/

theorem castN_val : ∀ m, (castN (znR k) m).val = md (k + 1) m
  | 0 => rfl
  | m + 1 => by
    show md (k + 1) ((mk k 1).val + (castN (znR k) m).val) = md (k + 1) (m + 1)
    rw [castN_val m]
    show md (k + 1) (md (k + 1) 1 + md (k + 1) m) = md (k + 1) (m + 1)
    rw [md_add_l (pos k), md_add_r (pos k), show 1 + m = m + 1 by lib_nat]

theorem castN_C_zero (hp : Prime1 k) (j : Nat) (hj : j < k) :
    castN (znR k) (C (k + 1) (j + 1)) = (znR k).zero :=
  eq_zero_of_val k ((castN_val k _).trans (md_zero_of_dvd (pos k) (prime_dvd_C k hp j hj)))

theorem pw_one {R : Type} (K : CRing R) : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one K n]; lib_ring

/-- **(y + 1)^p = y^p + 1.** -/
theorem frob_one (hp : Prime1 k) (y : ZN k) :
    pw (znR k) ((znR k).add y (znR k).one) (k + 1) = (znR k).add (pw (znR k) y (k + 1)) (znR k).one := by
  let K := znR k
  rw [binom K y K.one (k + 1), show k + 1 + 1 = 1 + (k + 1) by lib_nat, sum_rng_add, sum_rng_one,
    sum_rng_succ (toSemi K) _ k]
  have hmid : sum (toSemi K) (fun j => T K y K.one (k + 1) (1 + j)) (rng k) = K.zero := by
    have : sum (toSemi K) (fun j => T K y K.one (k + 1) (1 + j)) (rng k) = sum (toSemi K) (fun _ => K.zero) (rng k) := by
      apply sum_ext_mem (toSemi K)
      intro j hj
      show K.mul (castN K (C (k + 1) (1 + j))) _ = K.zero
      rw [show 1 + j = j + 1 by lib_nat, castN_C_zero k hp j (mem_rng hj)]
      lib_ring
    rw [this]; exact sum_zero (toSemi K) _
  rw [hmid]
  have h0 : T K y K.one (k + 1) 0 = K.one := by
    show K.mul (castN K (C (k + 1) 0)) (K.mul K.one (pw K K.one (k + 1))) = K.one
    rw [C_zero_right, pw_one]
    show K.mul (K.add K.one K.zero) (K.mul K.one K.one) = K.one
    lib_ring
  have hk : T K y K.one (k + 1) (1 + k) = pw K y (k + 1) := by
    show K.mul (castN K (C (k + 1) (1 + k))) (K.mul (pw K y (1 + k)) (pw K K.one ((k + 1) - (1 + k)))) = pw K y (k + 1)
    rw [show 1 + k = k + 1 by lib_nat, C_self]
    show K.mul (K.add K.one K.zero) (K.mul (pw K y (k + 1)) (pw K K.one ((k + 1) - (k + 1)))) = pw K y (k + 1)
    rw [show (k + 1) - (k + 1) = 0 from sub_add_self (k + 1) 0]
    show K.mul (K.add K.one K.zero) (K.mul (pw K y (k + 1)) K.one) = pw K y (k + 1)
    lib_ring
  show K.add (T K y K.one (k + 1) 0) (K.add (K.zero) (T K y K.one (k + 1) (1 + k))) = _
  rw [h0, hk]
  show K.add K.one (K.add K.zero (pw K y (k + 1))) = K.add (pw K y (k + 1)) K.one
  lib_ring

theorem mk_succ (n : Nat) : mk k (n + 1) = (znR k).add (mk k n) (znR k).one := by
  apply ext k
  show md (k + 1) (n + 1) = md (k + 1) (md (k + 1) n + md (k + 1) 1)
  rw [md_add_l (pos k), md_add_r (pos k)]

/-- **Fermat.** x^p = x. -/
theorem fermat (hp : Prime1 k) (x : ZN k) : pw (znR k) x (k + 1) = x := by
  have h : ∀ n, pw (znR k) (mk k n) (k + 1) = mk k n := by
    intro n
    induction n with
    | zero =>
      show (znR k).mul (pw (znR k) (mk k 0) k) (mk k 0) = mk k 0
      have : mk k 0 = (znR k).zero := rfl
      rw [this]; exact mul_zero (znR k) _
    | succ n ih => rw [mk_succ, frob_one k hp, ih]
  rw [← mk_val k x]; exact h x.val

/-- x ≠ 0 ⇒ x^(p−1) = 1. -/
theorem fermat_unit (hp : Prime1 k) (x : ZN k) (hx : x ≠ (znR k).zero) : pw (znR k) x k = (znR k).one := by
  have h := fermat k hp x
  have e : (znR k).mul x (sub (znR k) (pw (znR k) x k) (znR k).one) = (znR k).zero := by
    have : (znR k).mul x (sub (znR k) (pw (znR k) x k) (znR k).one)
        = sub (znR k) ((znR k).mul (pw (znR k) x k) x) x := by lib_ring
    rw [this]
    show sub (znR k) (pw (znR k) x (k + 1)) x = (znR k).zero
    rw [h]; lib_ring
  cases zp_noZD k hp _ _ e with
  | inl h0 => exact absurd h0 hx
  | inr h1 => exact LibVieta.sub_zero_eq (znR k) _ _ h1

/-- Test: 3^7 = 3 in 𝔽_7 (by value). -/
example : (pw (znR 6) (mk 6 3) 7).val = 3 := rfl

end LibFermat

#print axioms LibFermat.absorb
#print axioms LibFermat.prime_dvd_C
#print axioms LibFermat.frob_one
#print axioms LibFermat.fermat
#print axioms LibFermat.fermat_unit

#print axioms LibFermat.C_one
#print axioms LibFermat.C_self
#print axioms LibFermat.castN_val
#print axioms LibFermat.castN_C_zero
#print axioms LibFermat.pw_one
#print axioms LibFermat.mk_succ
