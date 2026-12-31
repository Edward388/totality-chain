/-
  lib/WilsonConv.lean — T46 shared library, cycle 134: converse of Wilson — if (n−1)! ≡ −1 (mod n) then n is prime.

    fact n, factMod n m        n!, n! mod m (checked remainder LibFPM.mm at each step)
    factMod_spec               m > 0 ⇒ factMod n m = md m (n!)
    dvd_fact                   1 ≤ d ≤ n ⇒ d ∣ n!
    wilson_conv                2 ≤ n, md n ((n−1)! + 1) = 0 ⇒ the divisors are 1, n
    test: 101 by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FastPowMod
import lib.PrimePow
import lib.IntRing

namespace LibWilsonC
open LibMod LibFPM

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

def factMod (m : Nat) : Nat → Nat
  | 0 => mm m 1
  | n + 1 => mm m (factMod m n * (n + 1))

theorem factMod_spec {m : Nat} (hm : 0 < m) : ∀ n, factMod m n = md m (fact n)
  | 0 => mm_eq hm 1
  | n + 1 => by
    show mm m (factMod m n * (n + 1)) = md m (fact n * (n + 1))
    rw [mm_eq hm, factMod_spec hm n, md_mul_l hm]

theorem dvd_fact {d : Nat} (hd : 1 ≤ d) : ∀ n, d ≤ n → d ∣ fact n
  | 0, h => absurd (Nat.le_trans hd h) (by decide)
  | n + 1, h => by
    cases Nat.lt_or_eq_of_le h with
    | inl hl => exact LibGcd.dvd_mul_right' (dvd_fact hd n (Nat.le_of_lt_succ hl)) _
    | inr he => rw [he]; exact ⟨fact n, by show fact n * (n + 1) = (n + 1) * fact n; lib_nat⟩

/-- **Converse of Wilson.** -/
theorem wilson_conv {n : Nat} (h0 : md (n + 2) (fact (n + 1) + 1) = 0) : ∀ d, d ∣ n + 2 → d = 1 ∨ d = n + 2 := by
  have hpos : 0 < n + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have hdvd := dvd_of_md_zero h0
  intro d hd
  have dpos := LibPrimePow.pos_of_dvd hpos hd
  have dle := LibOrd.le_of_dvd' hpos hd
  cases Nat.lt_or_eq_of_le dle with
  | inr he => exact Or.inr he
  | inl hlt =>
    left
    have h1 : d ∣ fact (n + 1) := dvd_fact dpos (n + 1) (Nat.le_of_lt_succ hlt)
    have h2 : d ∣ fact (n + 1) + 1 := LibGcd.dvd_trans' hd hdvd
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    apply LibGcd.dvd_one'
    apply LibGcd.idv_nat
    refine ⟨Int.ofNat b - Int.ofNat a, ?_⟩
    have e : Int.ofNat (fact (n + 1)) + 1 = Int.ofNat d * Int.ofNat b := by
      show Int.ofNat (fact (n + 1) + 1) = Int.ofNat (d * b); rw [hb]
    have e2 : Int.ofNat (fact (n + 1)) = Int.ofNat d * Int.ofNat a := by
      show Int.ofNat (fact (n + 1)) = Int.ofNat (d * a); rw [ha]
    calc Int.ofNat 1 = (Int.ofNat (fact (n + 1)) + 1) - Int.ofNat (fact (n + 1)) := by lib_int
      _ = Int.ofNat d * Int.ofNat b - Int.ofNat d * Int.ofNat a := by rw [e, ← e2]
      _ = Int.ofNat d * (Int.ofNat b - Int.ofNat a) := by lib_int

set_option maxRecDepth 20000 in
example : ∀ d, d ∣ 101 → d = 1 ∨ d = 101 :=
  wilson_conv (n := 99) (by rw [← md_add_l (by decide), ← factMod_spec (by decide)]; decide)

end LibWilsonC

#print axioms LibWilsonC.factMod_spec
#print axioms LibWilsonC.wilson_conv

#print axioms LibWilsonC.dvd_fact
