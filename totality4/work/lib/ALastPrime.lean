/-
  lib/ALastPrime.lean — T46 shared library (each prime of a perfect number divides another local factor of σ):
    sgL L               Π σ(p_i^{e_i}) (σ(p^e) = sgN p e, Nat)
    sig_pow_eq          σ(p^e) = sgN p e (p prime, as Int)
    sig_list_eq         σ(n_L) = sgL L (distinct primes)
    sgN_one_mod         sgN p e = 1 + p·c  (so p ∤ σ(p^e) for p > 1)
    prime_dvd_other     σ(n) = 2n, (P, f) ∈ front with f ≥ 1  ⇒  P + 1 divides σ(p_j^{e_j}) for some other entry
  With bounded exponents this makes the largest prime of an odd perfect number range over finitely many values.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABoxCheck
import lib.ASigDvdOrd

namespace LibALastPrime
open DetChain LibInt LibAOddPerfectList LibABoxCheck LibASigDvdOrd LibMod

def sgL : List (Nat × Nat) → Nat
  | [] => 1
  | x :: L => sgN (x.1 + 1) x.2 * sgL L

def anyL {α : Type} (f : α → Prop) : List α → Prop
  | [] => False
  | x :: L => f x ∨ anyL f L

theorem sig_pow_eq {P : Nat} (hp : LibPrimePow.Prime (P + 1)) (e : Nat) :
    LibDivFun.sig intR 1 ((P + 1) ^ e) = ((sgN (P + 1) e : Nat) : Int) := by
  obtain ⟨S, hS⟩ := LibASigmaSub.sig_nn 1 ((P + 1) ^ e)
  have hc := closed_nat hp e S hS
  have hP0 : 0 < P := by
    cases P with
    | zero => exact absurd hp.1 (Nat.lt_irrefl 1)
    | succ k => exact Nat.succ_pos k
  have hc' : P * S + 1 = (P + 1) ^ (e + 1) := hc.trans (Nat.mul_comm _ _)
  rw [hS, closed_eq hP0 hc']

theorem sig_list_eq : ∀ L : List (Nat × Nat), primesP L → distinctP L →
    LibDivFun.sig intR 1 (nval L) = ((sgL L : Nat) : Int)
  | [], _, _ => rfl
  | x :: L, hp, hd => by
    have hX := LibMobiusPow.pw_pos (Nat.succ_pos x.1) x.2
    have hmul : LibDivFun.sig intR 1 (nval (x :: L))
        = LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) * LibDivFun.sig intR 1 (nval L) :=
      LibASigmaHecke.sig_mul_cop 1 hX (nval_pos L) (cop_list hp.1 x.2 L hp.2 hd.1)
    rw [hmul, sig_pow_eq hp.1 x.2, sig_list_eq L hp.2 hd.2]
    rfl

theorem sgN_one_mod (p : Nat) : ∀ e, ∃ c, sgN p e = 1 + p * c
  | 0 => ⟨0, by show 1 = 1 + p * 0; lib_nat⟩
  | e + 1 => by
    obtain ⟨c, hc⟩ := sgN_one_mod p e
    refine ⟨c + p ^ e, ?_⟩
    show sgN p e + p ^ e * p = 1 + p * (c + p ^ e)
    rw [hc]
    generalize p ^ e = v
    lib_nat

theorem not_dvd_sgN {p : Nat} (h1 : 1 < p) (e : Nat) (h : p ∣ sgN p e) : False := by
  have p0 : 0 < p := Nat.lt_trans Nat.zero_lt_one h1
  obtain ⟨c, hc⟩ := sgN_one_mod p e
  have z := md_zero_of_dvd p0 h
  rw [hc, md_add_mul p0, md_of_lt p0 h1] at z
  exact Nat.noConfusion z

theorem dvd_any {q : Nat} (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (h1 : 1 < q) :
    ∀ L : List (Nat × Nat), q ∣ sgL L → anyL (fun y => q ∣ sgN (y.1 + 1) y.2) L
  | [], h => by
    obtain ⟨c, hc⟩ := h
    cases c with
    | zero => exact Nat.noConfusion hc
    | succ c =>
      have : q * (c + 1) = q * c + q := rfl
      have e : (1 : Nat) = q * c + q := hc.trans this
      have hle : q ≤ 1 := by rw [e]; exact Nat.le_add_left q (q * c)
      exact absurd (Nat.lt_of_lt_of_le h1 hle) (Nat.lt_irrefl 1)
  | x :: L, h => by
    cases LibGcd.euclid_prime hq h with
    | inl e => exact Or.inl e
    | inr e => exact Or.inr (dvd_any hq h1 L e)

/-- **Each prime of a perfect number divides the local σ-factor of another prime.** -/
theorem prime_dvd_other (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hd : distinctP (x :: L))
    (hf : 0 < x.2) (h : Perf (x :: L)) : anyL (fun y => (x.1 + 1) ∣ sgN (y.1 + 1) y.2) L := by
  have hq := hp.1
  have hS : sgL (x :: L) = 2 * nval (x :: L) := Int.ofNat.inj ((sig_list_eq _ hp hd).symm.trans h)
  have hn : (x.1 + 1) ∣ nval (x :: L) := by
    cases hx : x.2 with
    | zero => rw [hx] at hf; exact absurd hf (Nat.lt_irrefl 0)
    | succ f =>
      refine ⟨(x.1 + 1) ^ f * nval L, ?_⟩
      show (x.1 + 1) ^ x.2 * nval L = (x.1 + 1) * ((x.1 + 1) ^ f * nval L)
      rw [hx]
      show (x.1 + 1) ^ f * (x.1 + 1) * nval L = (x.1 + 1) * ((x.1 + 1) ^ f * nval L)
      generalize (x.1 + 1) ^ f = v; generalize x.1 + 1 = q; generalize nval L = w
      lib_nat
  have h2 : (x.1 + 1) ∣ sgN (x.1 + 1) x.2 * sgL L := by
    obtain ⟨c, hc⟩ := hn
    refine ⟨2 * c, ?_⟩
    show sgL (x :: L) = (x.1 + 1) * (2 * c)
    rw [hS, hc]
    generalize x.1 + 1 = q
    lib_nat
  cases LibGcd.euclid_prime hq.2 h2 with
  | inl e => exact (not_dvd_sgN hq.1 x.2 e).elim
  | inr e => exact dvd_any hq.2 hq.1 L e

/-- Example: 13 ∣ σ(3²) = 13 is the kind of link used (with q = 13 coming from σ(3²)). -/
theorem ex13 : (13 : Nat) ∣ sgN 3 2 := ⟨1, rfl⟩

end LibALastPrime

#print axioms LibALastPrime.sig_pow_eq
#print axioms LibALastPrime.sig_list_eq
#print axioms LibALastPrime.sgN_one_mod
#print axioms LibALastPrime.not_dvd_sgN
#print axioms LibALastPrime.dvd_any
#print axioms LibALastPrime.prime_dvd_other
#print axioms LibALastPrime.ex13
