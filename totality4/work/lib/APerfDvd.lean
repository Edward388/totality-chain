/-
  lib/APerfDvd.lean — T46 shared library (prime divisors of σ(p^a) must divide a perfect number):
    entryP x L          x is one of the entries of L
    memQ L q            q is one of the primes p_i = P_i + 1 of L
    sig_entry_dvd       σ(p_i^(a_i)) divides σ(nval L)
    prime_in            q prime, q ∣ nval L  ⇒  memQ L q
    odd_prime_in        σ(n) = 2n, q odd prime, q ∣ σ(p_i^(a_i))  ⇒  q is one of the primes of n
    sig_eq_of_closed    (P S v) P S + 1 = v ⇒ S fixed (σ(3^2) = 13, σ(11^2) = 133, ...)
    a_ne2_35_11         3^a 5^b 11^c s^d perfect with a = 2  ⇒  s = 13
    c_ne2_35_11         3^a 5^b 11^c s^d perfect with c = 2  ⇒  s = 7 or s = 19
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddEuler
import lib.Valuation

namespace LibAPerfDvd
open DetChain LibInt LibAOddPerfectList LibAOddEuler

def entryP (x : Nat × Nat) : List (Nat × Nat) → Prop
  | [] => False
  | y :: L => x = y ∨ entryP x L

def memQ : List (Nat × Nat) → Nat → Prop
  | [], _ => False
  | y :: L, q => q = y.1 + 1 ∨ memQ L q

/-- **σ of an entry divides σ(n).** -/
theorem sig_entry_dvd (x : Nat × Nat) (Sx : Nat) (hx : LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) = (Sx : Int)) :
    ∀ L : List (Nat × Nat), primesP L → distinctP L → entryP x L → ∀ S : Nat,
      LibDivFun.sig intR 1 (nval L) = (S : Int) → Sx ∣ S
  | [], _, _, he, _, _ => he.elim
  | y :: L, hp, hd, he, S, hS => by
    obtain ⟨Sy, SL, hy, hL, e⟩ := sig_split y L hp hd S hS
    rw [e]
    cases he with
    | inl h =>
      subst h
      have : Sx = Sy := Int.ofNat.inj (hx.symm.trans hy)
      rw [this]; exact ⟨SL, rfl⟩
    | inr h =>
      obtain ⟨k, hk⟩ := sig_entry_dvd x Sx hx L hp.2 hd.2 h SL hL
      exact ⟨Sy * k, by rw [hk]; generalize Sx = u; generalize Sy = v; lib_nat⟩

theorem prime_dvd_pow {q p : Nat} (hq : LibPrimePow.Prime q) (hp : LibPrimePow.Prime p) (a : Nat)
    (h : q ∣ p ^ a) : q = p := by
  obtain ⟨j, _, hj⟩ := LibMobiusPow.dvd_prime_pow hp a q h
  cases j with
  | zero => rw [hj] at hq; exact absurd hq.1 (Nat.lt_irrefl 1)
  | succ j =>
    have hpq : p ∣ q := ⟨p ^ j, by rw [hj]; show p ^ j * p = p * p ^ j; exact Nat.mul_comm _ _⟩
    cases hq.2 p hpq with
    | inl h1 => rw [h1] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
    | inr h2 => exact h2.symm

theorem not_dvd_one {q : Nat} (hq : LibPrimePow.Prime q) (h : q ∣ 1) : False := by
  have := LibPrimePow.le_of_dvd (Nat.lt_succ_self 0) h
  exact absurd (Nat.lt_of_lt_of_le hq.1 this) (Nat.lt_irrefl 1)

/-- **A prime dividing n is one of its listed primes.** -/
theorem prime_in {q : Nat} (hq : LibPrimePow.Prime q) :
    ∀ L : List (Nat × Nat), primesP L → q ∣ nval L → memQ L q
  | [], _, h => not_dvd_one hq h
  | y :: L, hp, h => by
    cases LibVal.euclid hq (show q ∣ (y.1 + 1) ^ y.2 * nval L from h) with
    | inl h1 => exact Or.inl (prime_dvd_pow hq hp.1 y.2 h1)
    | inr h2 => exact Or.inr (prime_in hq L hp.2 h2)

/-- **Odd prime factors of σ(p_i^(a_i)) divide a perfect number.** -/
theorem odd_prime_in (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L)
    (h : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int))
    (x : Nat × Nat) (hx : entryP x L) (Sx : Nat) (hSx : LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) = (Sx : Int))
    {q : Nat} (hq : LibPrimePow.Prime q) (hq2 : q ≠ 2) (hqS : q ∣ Sx) : memQ L q := by
  have hS : LibDivFun.sig intR 1 (nval L) = ((2 * nval L : Nat) : Int) := h
  obtain ⟨k, hk⟩ := sig_entry_dvd x Sx hSx L hp hd hx _ hS
  obtain ⟨m, hm⟩ := hqS
  have h2n : q ∣ 2 * nval L := ⟨m * k, by rw [hk, hm]; generalize q = u; generalize m = v; lib_nat⟩
  cases LibVal.euclid hq h2n with
  | inl h2 =>
    cases LibPrimePow.le_of_dvd (by decide : 0 < 2) h2 |> Nat.lt_or_eq_of_le with
    | inl hl =>
      exact absurd (Nat.lt_of_lt_of_le hq.1 (Nat.le_of_lt_succ hl)) (Nat.lt_irrefl 1)
    | inr he => exact absurd he hq2
  | inr hn => exact prime_in hq L hp hn

theorem sig_eq_of_closed {P S T v : Nat} (hP : 0 < P) (h : P * S + 1 = v) (hT : P * T + 1 = v) : S = T :=
  Nat.eq_of_mul_eq_mul_left hP (Nat.succ.inj (h.trans hT.symm))

/-! ### Applications: 3^a 5^b 11^c s^d -/

def Q4 (a b c S d : Nat) : List (Nat × Nat) := [(2, a), (4, b), (10, c), (S, d)]

theorem p5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p19 : LibPrimePow.Prime 19 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem memQ4 {a b c S d q : Nat} (h : memQ (Q4 a b c S d) q) (h3 : q ≠ 3) (h5 : q ≠ 5) (h11 : q ≠ 11) : q = S + 1 := by
  rcases h with e | e | e | e | e
  · exact absurd e h3
  · exact absurd e h5
  · exact absurd e h11
  · exact e
  · exact e.elim

/-- **Exponent 2 at 3 forces 13 ∣ n.** -/
theorem a_ne2_35_11 (b c S d : Nat) (hp : primesP (Q4 2 b c S d)) (hd : distinctP (Q4 2 b c S d))
    (h : LibDivFun.sig intR 1 (nval (Q4 2 b c S d)) = 2 * ((nval (Q4 2 b c S d) : Nat) : Int)) : S = 12 := by
  obtain ⟨Sx, hSx⟩ := sig_nat (3 ^ 2)
  have hc := closed_nat (P := 2) hp.1 2 Sx hSx
  have e : Sx = 13 := sig_eq_of_closed (by decide) hc (rfl : 2 * 13 + 1 = (2 + 1) * (2 + 1) ^ 2)
  have hm := odd_prime_in _ hp hd h (2, 2) (Or.inl rfl) Sx hSx p13 (by decide) (by rw [e]; exact ⟨1, rfl⟩)
  exact Nat.succ.inj (memQ4 hm (by decide) (by decide) (by decide)).symm

/-- **Exponent 2 at 11 forces 7 · 19 ∣ n.** -/
theorem c_ne2_35_11 (a b S d : Nat) (hp : primesP (Q4 a b 2 S d)) (hd : distinctP (Q4 a b 2 S d))
    (h : LibDivFun.sig intR 1 (nval (Q4 a b 2 S d)) = 2 * ((nval (Q4 a b 2 S d) : Nat) : Int)) : S = 6 ∧ S = 18 := by
  obtain ⟨Sx, hSx⟩ := sig_nat (11 ^ 2)
  have hc := closed_nat (P := 10) hp.2.2.1 2 Sx hSx
  have e : Sx = 133 := sig_eq_of_closed (by decide) hc (rfl : 10 * 133 + 1 = (10 + 1) * (10 + 1) ^ 2)
  have hx : entryP (10, 2) (Q4 a b 2 S d) := Or.inr (Or.inr (Or.inl rfl))
  have m7 := odd_prime_in _ hp hd h (10, 2) hx Sx hSx p7 (by decide) (by rw [e]; exact ⟨19, rfl⟩)
  have m19 := odd_prime_in _ hp hd h (10, 2) hx Sx hSx p19 (by decide) (by rw [e]; exact ⟨7, rfl⟩)
  exact ⟨Nat.succ.inj (memQ4 m7 (by decide) (by decide) (by decide)).symm,
    Nat.succ.inj (memQ4 m19 (by decide) (by decide) (by decide)).symm⟩

/-- **So a 4-factor perfect number 3^a 5^b 11^c s^d never has c = 2.** -/
theorem c_ne2 (a b S d : Nat) (hp : primesP (Q4 a b 2 S d)) (hd : distinctP (Q4 a b 2 S d))
    (h : LibDivFun.sig intR 1 (nval (Q4 a b 2 S d)) = 2 * ((nval (Q4 a b 2 S d) : Nat) : Int)) : False := by
  obtain ⟨h6, h18⟩ := c_ne2_35_11 a b S d hp hd h
  rw [h6] at h18
  exact absurd h18 (by decide)

end LibAPerfDvd

#print axioms LibAPerfDvd.sig_entry_dvd
#print axioms LibAPerfDvd.prime_in
#print axioms LibAPerfDvd.odd_prime_in
#print axioms LibAPerfDvd.a_ne2_35_11
#print axioms LibAPerfDvd.c_ne2

#print axioms LibAPerfDvd.prime_dvd_pow
#print axioms LibAPerfDvd.not_dvd_one
#print axioms LibAPerfDvd.sig_eq_of_closed
#print axioms LibAPerfDvd.p5
#print axioms LibAPerfDvd.p7
#print axioms LibAPerfDvd.p13
#print axioms LibAPerfDvd.p19
#print axioms LibAPerfDvd.memQ4
#print axioms LibAPerfDvd.c_ne2_35_11
