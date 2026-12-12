/-
  lang/Ell13c — T43: **infinitely many primes p ≡ 12 (mod 13)** (Euclid-type, f = minimal polynomial of 2cos(2π/13)).
  g(n) = f(n) = Q(n) − P(n) with Q = 1n^6 + 1n^5 + 6n^2 + 3n^1,
  P = 5n^4 + 4n^3 + 1. For n = 13·B!, N₀ = g(n) ≡ −1 (mod 13); every prime factor q is odd, f has a
  root mod q, so (Ell13b.root) q ≡ ±1 (mod 13) or q = 13, and q = 13 is impossible; some factor is ≡ 12 and it does not divide n.
    mod13, cofactor, rem_minus, l_zero, allowed, has, inf    (generated)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Ell13b
import lang.Fp2Sqrt
import lang.PrimeOneModQ
import lang.TwoPower
import lang.Nine9c

namespace Ell13

open FTAChain ZMod InfSplit

theorem add_cancel (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_cancel a b c (Nat.succ.inj h)

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem le_mul_self (a n : Nat) (hn : 1 ≤ n) : a ≤ a * n :=
  match n, hn with
  | n' + 1, _ => Nat.le_trans (Nat.le_add_left a (a * n')) (Nat.le_of_eq (by lib_nat))

theorem modL (n : Nat) : ∃ a r, n = a * 13 + r ∧ r < 13 :=
  match div_exists 12 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (13 : Nat) = 12 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor (b N' a : Nat) (h : (b * 13 + 1) * N' = a * 13 + 12) : ∃ c, N' = c * 13 + 12 :=
  match modL N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 13 + 1) * N' = (b * 13 * c + b * r + c) * 13 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, Nine.uniq_rem 13 _ _ r 12 hr (Nat.lt_succ_self 12) h]⟩

theorem rem_minus (N A B : Nat) (h : N + (A * 13 + 1) = B * 13) : ∃ c, N = c * 13 + 12 := by
  obtain ⟨c, r, hc, hr⟩ := modL N
  cases Nat.lt_or_ge (r + 1) 13 with
  | inl hlt =>
    have e : (c + A) * 13 + (r + 1) = B * 13 + 0 := by rw [Nat.add_zero, ← h, hc]; lib_nat
    exact absurd (Nine.uniq_rem 13 _ _ _ _ hlt (Nat.zero_lt_succ 12) e) (fun h' => Nat.noConfusion h')
  | inr hge =>
    have e : r = 12 := Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.le_of_succ_le_succ hge)
    exact ⟨c, by rw [hc, e]⟩

theorem l_zero (m : Nat) (h : lnum m = (ring (2 * m + 1 + 1)).zero) : 2 * m + 1 + 1 + 1 = 13 := by
  have e : lnum m = mk (2 * m + 1 + 1) 13 := by
    unfold lnum
    rw [show (ring (2 * m + 1 + 1)).zero = mk (2 * m + 1 + 1) 0 from rfl, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one]
  rw [e, show (ring (2 * m + 1 + 1)).zero = mk (2 * m + 1 + 1) 0 from rfl] at h
  unfold mk at h
  have h0 : md (2 * m + 1 + 1) 13 = md (2 * m + 1 + 1) 0 := Subtype.mk.inj h
  match m, h0 with
  | 0, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 1, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 2, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 3, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 4, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 5, _ => rfl
  | k + 6, h0 =>
    rw [md_small _ 13 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_trans (Nat.le_add_left 14 (2 * k + 1)) (Nat.le_of_eq (by lib_nat))))] at h0
    exact Nat.noConfusion h0

theorem allowed (n N l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hN : N + (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1) = n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n) (hdv : Dv (l + 1 + 1) N) :
    (∃ a, l + 1 + 1 = a * 13 + 1) ∨ (∃ a, l + 1 + 1 = a * 13 + 12) ∨ l + 1 + 1 = 13 := by
  rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    obtain ⟨r, hr⟩ := hdv
    rw [hr] at hN
    rcases EveryPrime.nat_even_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hQe : n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n = (n * n * n * n * n * i + n * n * n * n * i + n * i + n * i + n * i + n * i + n * i + n * i + i + i + i) * 2 := by
        calc _ = n * n * n * n * n * (2 * i) + n * n * n * n * (2 * i) + n * (2 * i) + n * (2 * i) + n * (2 * i) + n * (2 * i) + n * (2 * i) + n * (2 * i) + (2 * i) + (2 * i) + (2 * i) := by rw [← hi]
          _ = _ := by lib_nat
      have hPe : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n = (n * n * n * i + n * n * n * i + n * n * n * i + n * n * n * i + n * n * n * i + n * n * i + n * n * i + n * n * i + n * n * i) * 2 := by
        calc _ = n * n * n * (2 * i) + n * n * n * (2 * i) + n * n * n * (2 * i) + n * n * n * (2 * i) + n * n * n * (2 * i) + n * n * (2 * i) + n * n * (2 * i) + n * n * (2 * i) + n * n * (2 * i) := by rw [← hi]
          _ = _ := by lib_nat
      exact odd_not_dv2 (r + (n * n * n * i + n * n * n * i + n * n * n * i + n * n * n * i + n * n * n * i + n * n * i + n * n * i + n * n * i + n * n * i)) (n * n * n * n * n * i + n * n * n * n * i + n * i + n * i + n * i + n * i + n * i + n * i + i + i + i) (by
        calc _ = r * 2 + (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1) := by rw [hPe]; lib_nat
          _ = _ := hN
          _ = _ := hQe)
    · have hQo : n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n = 11 + (i * ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1))) * 2 := add_cancel _ _ ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1)) (by
        calc n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n + ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1)) = 11 + n * ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1)) := by lib_nat
          _ = 11 + (2 * i + 1) * ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1)) := by rw [hi]
          _ = _ := by lib_nat)
      have hPo : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n = 9 + (i * ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n))) * 2 := add_cancel _ _ ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n)) (by
        calc n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n)) = 9 + n * ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n)) := by lib_nat
          _ = 9 + (2 * i + 1) * ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n)) := by rw [hi]
          _ = _ := by lib_nat)
      exact odd_not_dv2 (5 + i * ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1))) (r + i * ((1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n + n * n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n) + (1 + n + n * n)) + 5) (by
        calc _ = 11 + (i * ((1 + n + n * n + n * n * n + n * n * n * n + n * n * n * n * n) + (1 + n + n * n + n * n * n + n * n * n * n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1 + n) + (1) + (1) + (1))) * 2 := by lib_nat
          _ = n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n := hQo.symm
          _ = r * 2 + (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1) := hN.symm
          _ = _ := by rw [hPo]; lib_nat)
  · subst hm
    have hx : fr m (mk (2 * m + 1 + 1) n) = (ring (2 * m + 1 + 1)).zero := by
      have h1 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((mk (2 * m + 1 + 1) n))) ((mk (2 * m + 1 + 1) n))) ((mk (2 * m + 1 + 1) n)) = mk (2 * m + 1 + 1) (n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n) := by
        repeat (first | rw [TwoPower.mk_mul] | rw [PrimeOneModQ.mk_add] | rw [TwoPower.mk_add_one])
      have h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n))) (ring (2 * m + 1 + 1)).one = mk (2 * m + 1 + 1) (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1) := by
        repeat (first | rw [TwoPower.mk_mul] | rw [PrimeOneModQ.mk_add] | rw [TwoPower.mk_add_one])
      have h0 : mk (2 * m + 1 + 1) N = (ring (2 * m + 1 + 1)).zero := Subtype.ext (by
        show md (2 * m + 1 + 1) N = md (2 * m + 1 + 1) 0
        rw [dv_md_zero _ N hdv]; rfl)
      have h3 : (ring (2 * m + 1 + 1)).add (mk (2 * m + 1 + 1) N) (mk (2 * m + 1 + 1) (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1)) = mk (2 * m + 1 + 1) (n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n) := by
        rw [PrimeOneModQ.mk_add, hN]
      rw [h0, ← h1, ← h2] at h3
      unfold fr
      generalize mk (2 * m + 1 + 1) n = x at h3
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) ((ring (2 * m + 1 + 1)).mul (x) x)) (x)) (x)) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) x) x)) (ring (2 * m + 1 + 1)).one)) := by rw [h3]
        _ = (ring (2 * m + 1 + 1)).zero := by lib_ring
    rcases root m hq (Fp2Sqrt.two_ne m) _ hx with ⟨a, ha⟩ | ⟨a, ha⟩ | hl
    · exact Or.inl ⟨a, by rw [← ha]⟩
    · match a, ha with
      | 0, ha => exact absurd ha (fun h' => Nat.noConfusion h')
      | a + 1, ha => exact Or.inr (Or.inl ⟨a, Nat.succ.inj (by show 2 * m + 1 + 1 + 1 + 1 = a * 13 + 12 + 1; rw [ha, Nat.succ_mul])⟩)
    · exact Or.inr (Or.inr (l_zero m hl))

theorem has (n N0 : Nat) (hN : N0 + (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1) = n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n) (hc0 : ∃ c, N0 = c * 13 + 12) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * 13 + 12) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 13 + 12) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 13 + 10) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases allowed n N0 l hq hN hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩ | hL
    · match hlN with
      | ⟨N', hN'⟩ =>
      match cofactor b N' a (by rw [← hb, ← ha, hN']; lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match has n N0 hN hc0 G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hqL, hqN⟩ => exact ⟨q, hq', hqL, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩
    · exfalso
      obtain ⟨c, hc⟩ := hc0
      obtain ⟨r, hr⟩ := hlN0
      rw [hL] at hr
      exact absurd (Nine.uniq_rem 13 c r 12 0 (Nat.lt_succ_self 12) (Nat.zero_lt_succ 12)
        (by rw [← hc, hr]; rfl)) (fun h' => Nat.noConfusion h')

/-- **Infinitely many primes p ≡ 12 (mod 13).** -/
theorem inf (B : Nat) : ∃ b, (∀ d, Dv d (b * 13 + 12) → d = 1 ∨ d = b * 13 + 12) ∧ B < b * 13 + 12 := by
  obtain ⟨f, hf⟩ := fac_pos B
  obtain ⟨n, hk⟩ : ∃ n, n = (f + 1) * 13 := ⟨_, rfl⟩
  have hlen : 13 ≤ n := by rw [hk]; exact Nat.le_trans (Nat.le_add_left 13 (f * 13)) (Nat.le_of_eq (by lib_nat))
  have hM : 10 ≤ n := Nat.le_trans (Nat.le_add_left 10 3) hlen
  have hn : 1 ≤ n := Nat.le_trans (Nat.le_add_left 1 9) hM
  have hle : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1 ≤ n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n := by
    have h1 : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1 ≤ (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _)) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _))) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _))) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _))) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _))) (Nat.le_trans (le_mul_self (n * n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _)))) (Nat.le_trans (le_mul_self (n * n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _)))) (Nat.le_trans (le_mul_self (n * n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _)))) (Nat.le_trans (le_mul_self (n * n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _)))) (Nat.le_trans hn (Nat.le_trans (le_mul_self (n) n hn) (Nat.le_trans (le_mul_self (n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n) n hn) (Nat.le_trans (le_mul_self (n * n * n * n) n hn) (Nat.le_refl _))))))
    calc _ ≤ (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) + (n * n * n * n * n) := h1
      _ = 10 * (n * n * n * n * n) := by lib_nat
      _ ≤ n * (n * n * n * n * n) := Nat.mul_le_mul_right _ hM
      _ = n * n * n * n * n * n := by lib_nat
      _ ≤ _ := by rw [show n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n = n * n * n * n * n * n + (n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n) by lib_nat]; exact Nat.le_add_right _ _
  obtain ⟨N0, hN⟩ := le_dest _ _ hle
  generalize f + 1 = k at hf hk
  have hA : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n = (n * n * n * k + n * n * n * k + n * n * n * k + n * n * n * k + n * n * n * k + n * n * k + n * n * k + n * n * k + n * n * k) * 13 := by
    calc _ = n * n * n * (k * 13) + n * n * n * (k * 13) + n * n * n * (k * 13) + n * n * n * (k * 13) + n * n * n * (k * 13) + n * n * (k * 13) + n * n * (k * 13) + n * n * (k * 13) + n * n * (k * 13) := by rw [← hk]
      _ = _ := by lib_nat
  have hB : n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n = (n * n * n * n * n * k + n * n * n * n * k + n * k + n * k + n * k + n * k + n * k + n * k + k + k + k) * 13 := by
    calc _ = n * n * n * n * n * (k * 13) + n * n * n * n * (k * 13) + n * (k * 13) + n * (k * 13) + n * (k * 13) + n * (k * 13) + n * (k * 13) + n * (k * 13) + (k * 13) + (k * 13) + (k * 13) := by rw [← hk]
      _ = _ := by lib_nat
  obtain ⟨c, hc⟩ := rem_minus N0 (n * n * n * k + n * n * n * k + n * n * n * k + n * n * n * k + n * n * n * k + n * n * k + n * n * k + n * n * k + n * n * k) (n * n * n * n * n * k + n * n * n * n * k + n * k + n * k + n * k + n * k + n * k + n * k + k + k + k) (by rw [← hA, ← hB]; exact hN)
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := has n N0 hN ⟨c, hc⟩ N0 N0 (Nat.le_refl _) (dv_refl _) ⟨c, hc⟩
  refine ⟨b, by rw [← hb]; exact hq, ?_⟩
  rw [← hb]
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    obtain ⟨r, hr⟩ := dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h
    obtain ⟨s, hs⟩ : ∃ s, n = s * q := ⟨r * 13, by rw [hk, ← hf, hr]; lib_nat⟩
    have hQ : n * n * n * n * n * n + n * n * n * n * n + n * n + n * n + n * n + n * n + n * n + n * n + n + n + n = (n * n * n * n * n * s + n * n * n * n * s + n * s + n * s + n * s + n * s + n * s + n * s + s + s + s) * q := by
      calc _ = n * n * n * n * n * (s * q) + n * n * n * n * (s * q) + n * (s * q) + n * (s * q) + n * (s * q) + n * (s * q) + n * (s * q) + n * (s * q) + (s * q) + (s * q) + (s * q) := by rw [← hs]
        _ = _ := by lib_nat
    have hP : n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n = (n * n * n * s + n * n * n * s + n * n * n * s + n * n * n * s + n * n * n * s + n * n * s + n * n * s + n * n * s + n * n * s) * q := by
      calc _ = n * n * n * (s * q) + n * n * n * (s * q) + n * n * n * (s * q) + n * n * n * (s * q) + n * n * n * (s * q) + n * n * (s * q) + n * n * (s * q) + n * n * (s * q) + n * n * (s * q) := by rw [← hs]
        _ = _ := by lib_nat
    have hsum : Dv q (N0 + (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n + 1)) := ⟨_, by rw [hN, hQ]⟩
    have h2 : Dv q (n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n * n + n * n * n + n * n * n + n * n * n + n * n * n) := ⟨_, hP⟩
    have hq1 : q = (b * 13 + 11) + 1 := hb
    rw [hq1] at hqN hsum h2
    exact dv_one_absurd (b * 13 + 10) (dv_sub (b * 13 + 11) _ 1 h2 (dv_sub (b * 13 + 11) _ _ hqN hsum))

end Ell13

#print axioms Ell13.add_cancel
#print axioms Ell13.le_dest
#print axioms Ell13.le_mul_self
#print axioms Ell13.modL
#print axioms Ell13.cofactor
#print axioms Ell13.rem_minus
#print axioms Ell13.l_zero
#print axioms Ell13.allowed
#print axioms Ell13.has
#print axioms Ell13.inf
