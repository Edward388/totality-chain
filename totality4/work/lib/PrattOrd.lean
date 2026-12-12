/-
  lib/PrattOrd.lean — T46 shared library, cycle 128: Pratt certificate 1 — that the order is exactly k.

  In a commutative monoid (LibSemi.CSemi, with decidable equality): if a^k = 1, k is written as the product of a list G of prime factors (each g ∈ G prime),
  and for every q in G there is c with q·c = k and a^c ≠ 1, then IsOrd a k.
    prodL G                   product of a list
    prime_dvd_prod            prime q ∣ Π G (all elements of G prime) ⇒ q ∈ G
    ord_exact                 the conditions above ⇒ IsOrd a k
  (Next cycle: order p − 1 in ℤ/p ⇒ p prime — the Pratt certificate. For computational proofs of large primes.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OrdLift
import lib.Valuation

namespace LibPratt
open LibSemi LibOrd LibPrimePow

def prodL : List Nat → Nat
  | [] => 1
  | g :: G => g * prodL G

/-- **If a prime divides the product, it is in the list.** -/
theorem prime_dvd_prod {q : Nat} (hq : Prime q) : ∀ G : List Nat, (∀ g, g ∈ G → Prime g) → q ∣ prodL G → q ∈ G
  | [], _, h => by
    exfalso
    have := LibGcd.dvd_one' h
    rw [this] at hq; exact Nat.lt_irrefl 1 hq.1
  | g :: G, hG, h => by
    cases LibVal.euclid hq h with
    | inl hg =>
      cases (hG g (List.Mem.head _)).2 q hg with
      | inl h1 => rw [h1] at hq; exact absurd hq.1 (Nat.lt_irrefl 1)
      | inr h2 => rw [h2]; exact List.Mem.head _
    | inr hr => exact List.Mem.tail g (prime_dvd_prod hq G (fun x hx => hG x (List.Mem.tail g hx)) hr)

variable {R : Type} (K : CSemi R) [DecidableEq R]

/-- **The order is exactly k.** -/
theorem ord_exact (a : R) (k : Nat) (hk : 0 < k) (h1 : pw K a k = K.one) (G : List Nat)
    (hG : ∀ g, g ∈ G → Prime g) (hprod : prodL G = k)
    (hc : ∀ q, q ∈ G → ∃ c, q * c = k ∧ pw K a c ≠ K.one) : IsOrd K a k := by
  obtain ⟨n, hn⟩ := ord_exists K hk h1
  obtain ⟨m, hm⟩ := (ord_dvd K hn k).1 h1
  -- done if m = 1
  cases m with
  | zero => rw [hm, show n * 0 = 0 by lib_nat] at hk; exact absurd hk (Nat.lt_irrefl 0)
  | succ m =>
    cases m with
    | zero => rw [show n * (0 + 1) = n by lib_nat] at hm; rw [hm]; exact hn
    | succ m =>
      exfalso
      obtain ⟨q, hq, hqm⟩ := exists_prime_dvd (m + 2) (m + 2) (Nat.le_refl _) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
      have hqk : q ∣ prodL G := by
        rw [hprod, hm]; exact LibGcd.dvd_trans' hqm ⟨n, by lib_nat⟩
      obtain ⟨c, hqc, hac⟩ := hc q (prime_dvd_prod hq G hG hqk)
      obtain ⟨m', hm'⟩ := hqm
      -- q c = k = n (q m') ⇒ c = n m'
      have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
      have e : c * q = (n * m') * q := by
        rw [show c * q = q * c by lib_nat, hqc, hm, hm']; lib_nat
      have hc' := LibBurnside.nat_cancel hq0 _ _ e
      exact hac ((ord_dvd K hn c).2 ⟨m', hc'⟩)

end LibPratt

#print axioms LibPratt.prime_dvd_prod
#print axioms LibPratt.ord_exact
