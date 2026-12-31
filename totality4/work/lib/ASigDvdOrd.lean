/-
  lib/ASigDvdOrd.lean — T46 shared library (which primes divide σ(p^e): the multiplicative-order criterion):
    With the closed form P·S + 1 = v (P = p − 1, S = σ(p^e), v = p^(e+1)) and a prime q ∤ P:
    md_of_dvd        q ∣ x, 1 < q  ⇒  md q (x + 1) = 1
    dvd_of_md        md q (x + 1) = 1  ⇒  q ∣ x
    pow_of_dvd_sig   q ∣ S  ⇒  v ≡ 1 (mod q)
    dvd_sig_of_pow   v ≡ 1 (mod q), q prime, q ∤ P  ⇒  q ∣ S
    dvd_sig_ord      order table of p mod q (period N + 1):  q ∣ S  ⇒  (N + 1) ∣ e + 1
    sig_ord_dvd      (N + 1) ∣ e + 1, p^(N+1) ≡ 1  ⇒  q ∣ S   (q prime, q ∤ P)
    sgN, sgN_closed  σ(p^e) = Σ p^i,  (p − 1)·σ(p^e) + 1 = p^(e+1)
    dvd_e_of_dvd_sig, dvd_sig_of_dvd_e   p ≡ 1 (mod q):  q ∣ σ(p^e) ↔ q ∣ e + 1
    example          13 ∣ σ(3^e) ↔ 3 ∣ e + 1  (3 has order 3 mod 13)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APowCycle
import lib.Gcd
import lib.PrimeBridge

namespace LibASigDvdOrd
open LibMod LibAPowCycle

theorem md_of_dvd {q x : Nat} (hq : 1 < q) (h : q ∣ x) : md q (x + 1) = 1 := by
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.add_comm, md_add_mul (Nat.lt_trans Nat.zero_lt_one hq)]
  exact md_one hq

theorem dvd_of_md {q x : Nat} (h : md q (x + 1) = 1) : q ∣ x := by
  have s := spec q (x + 1)
  rw [h] at s
  exact ⟨dv q (x + 1), Nat.succ.inj s⟩

/-- **q ∣ σ(p^e) ⇒ p^(e+1) ≡ 1 (mod q).** -/
theorem pow_of_dvd_sig {q P S v : Nat} (hq : 1 < q) (hc : P * S + 1 = v) (h : q ∣ S) : md q v = 1 := by
  rw [← hc]
  obtain ⟨c, hc'⟩ := h
  exact md_of_dvd hq ⟨P * c, by rw [hc']; lib_nat⟩

/-- **p^(e+1) ≡ 1 (mod q), q prime, q ∤ p − 1 ⇒ q ∣ σ(p^e).** -/
theorem dvd_sig_of_pow {q P S v : Nat} (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hP : ¬ q ∣ P)
    (hc : P * S + 1 = v) (h : md q v = 1) : q ∣ S := by
  rw [← hc] at h
  cases LibGcd.euclid_prime hq (dvd_of_md h) with
  | inl h1 => exact (hP h1).elim
  | inr h2 => exact h2

/-- **Order criterion, necessity: q ∣ σ(p^e) ⇒ ord_q(p) ∣ e + 1** (order read from a Boolean table). -/
theorem dvd_sig_ord {q p P S N e : Nat} (hq : 1 < q) (hc : P * S + 1 = p ^ (e + 1))
    (hp : p ^ (N + 1) % q = 1)
    (ht : allBelow (fun r => Nat.beq r 0 || !(Nat.beq (p ^ r % q) 1)) N = true)
    (h : q ∣ S) : (N + 1) ∣ e + 1 :=
  order_of_table hq hp ht (e + 1) (pow_of_dvd_sig hq hc h)

/-- **Order criterion, sufficiency: ord_q(p) ∣ e + 1, q prime, q ∤ p − 1 ⇒ q ∣ σ(p^e).** -/
theorem sig_ord_dvd {q p P S N e : Nat} (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (h1 : 1 < q) (hP : ¬ q ∣ P)
    (hc : P * S + 1 = p ^ (e + 1)) (hp : p ^ (N + 1) % q = 1) (hd : (N + 1) ∣ e + 1) : q ∣ S := by
  obtain ⟨k, hk⟩ := hd
  have h0 : md q (p ^ (N + 1)) = 1 := (md_eq_mod (Nat.lt_trans Nat.zero_lt_one h1) _).trans hp
  have hv : md q (p ^ (e + 1)) = 1 := by
    rw [hk, pow_mul_n]
    exact pow_one_md h1 h0 k
  exact dvd_sig_of_pow hq hP hc hv

/-! ### The case p ≡ 1 (mod q) -/

/-- σ(p^e) = Σ_{i ≤ e} p^i. -/
def sgN (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => sgN p e + p ^ (e + 1)

theorem sgN_closed (P : Nat) : ∀ e, P * sgN (P + 1) e + 1 = (P + 1) ^ (e + 1)
  | 0 => by show P * 1 + 1 = 1 * (P + 1); lib_nat
  | e + 1 => by
    have ih := sgN_closed P e
    show P * (sgN (P + 1) e + (P + 1) ^ (e + 1)) + 1 = (P + 1) ^ (e + 1) * (P + 1)
    have h : P * (sgN (P + 1) e + (P + 1) ^ (e + 1)) + 1 = (P * sgN (P + 1) e + 1) + P * (P + 1) ^ (e + 1) := by
      generalize sgN (P + 1) e = a; generalize (P + 1) ^ (e + 1) = b; lib_nat
    rw [h, ih]
    generalize (P + 1) ^ (e + 1) = b; lib_nat

/-- p ≡ 1 (mod q) ⇒ σ(p^e) ≡ e + 1 (mod q). -/
theorem sgN_md {q p : Nat} (hq : 1 < q) (hp : md q p = 1) : ∀ e, md q (sgN p e) = md q (e + 1)
  | 0 => rfl
  | e + 1 => by
    have q0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
    show md q (sgN p e + p ^ (e + 1)) = md q (e + 1 + 1)
    have hpow : md q (p ^ (e + 1)) = md q 1 := (pow_one_md hq hp (e + 1)).trans (md_one hq).symm
    rw [md_add q0, sgN_md hq hp e, hpow, ← md_add q0]

theorem md_succ_of_dvd {q P : Nat} (hq : 1 < q) (h : q ∣ P) : md q (P + 1) = 1 := md_of_dvd hq h

theorem closed_eq {P S e : Nat} (hP0 : 0 < P) (hc : P * S + 1 = (P + 1) ^ (e + 1)) : S = sgN (P + 1) e :=
  Nat.eq_of_mul_eq_mul_left hP0 (Nat.succ.inj (hc.trans (sgN_closed P e).symm))

/-- **p ≡ 1 (mod q): q ∣ σ(p^e) ⇒ q ∣ e + 1.** -/
theorem dvd_e_of_dvd_sig {q P S e : Nat} (hq : 1 < q) (hP0 : 0 < P) (hqP : q ∣ P)
    (hc : P * S + 1 = (P + 1) ^ (e + 1)) (h : q ∣ S) : q ∣ e + 1 := by
  have q0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  rw [closed_eq hP0 hc] at h
  have z := md_zero_of_dvd q0 h
  rw [sgN_md hq (md_succ_of_dvd hq hqP) e] at z
  exact dvd_of_md_zero z

/-- **p ≡ 1 (mod q): q ∣ e + 1 ⇒ q ∣ σ(p^e).** -/
theorem dvd_sig_of_dvd_e {q P S e : Nat} (hq : 1 < q) (hP0 : 0 < P) (hqP : q ∣ P)
    (hc : P * S + 1 = (P + 1) ^ (e + 1)) (h : q ∣ e + 1) : q ∣ S := by
  have q0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  rw [closed_eq hP0 hc]
  have z := md_zero_of_dvd q0 h
  rw [← sgN_md hq (md_succ_of_dvd hq hqP) e] at z
  exact dvd_of_md_zero z

/-! ### Example: 3 has order 3 modulo 13 -/

theorem prime13 : ∀ d, d ∣ 13 → d = 1 ∨ d = 13 := fun d hd =>
  (LibPrimeB.prime_of_isPrimeB (by decide : LibPrimeTest.isPrimeB 13 = true)).2 d hd

theorem ex13 {S e : Nat} (hc : 2 * S + 1 = 3 ^ (e + 1)) (h : 13 ∣ S) : 3 ∣ e + 1 :=
  dvd_sig_ord (N := 2) (by decide) hc (by decide) (by decide) h

theorem not13 : ¬ 13 ∣ 2 := fun h => absurd (LibPrimePow.le_of_dvd (by decide) h) (by decide)

theorem ex13' {S e : Nat} (hc : 2 * S + 1 = 3 ^ (e + 1)) (h : 3 ∣ e + 1) : 13 ∣ S :=
  sig_ord_dvd (N := 2) prime13 (by decide) not13 hc (by decide) h

end LibASigDvdOrd

#print axioms LibASigDvdOrd.md_of_dvd
#print axioms LibASigDvdOrd.dvd_of_md
#print axioms LibASigDvdOrd.pow_of_dvd_sig
#print axioms LibASigDvdOrd.dvd_sig_of_pow
#print axioms LibASigDvdOrd.dvd_sig_ord
#print axioms LibASigDvdOrd.sig_ord_dvd
#print axioms LibASigDvdOrd.ex13
#print axioms LibASigDvdOrd.ex13'
#print axioms LibASigDvdOrd.sgN_closed
#print axioms LibASigDvdOrd.sgN_md
#print axioms LibASigDvdOrd.dvd_e_of_dvd_sig
#print axioms LibASigDvdOrd.dvd_sig_of_dvd_e

#print axioms LibASigDvdOrd.md_succ_of_dvd
#print axioms LibASigDvdOrd.closed_eq
#print axioms LibASigDvdOrd.prime13
#print axioms LibASigDvdOrd.not13
