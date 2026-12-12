/-
  lib/InfNotOne.lean — T46 shared library, cycle 225: for m ≥ 3 there are infinitely many primes not ≡ 1 mod m.

    inf_not_one      3 ≤ m ⇒ ∀ B, ∃ prime q > B, q mod m ≠ 1 ∧ ¬ q ∣ m        (N_B = m·B! − 1)
  (Generalizes InfDemo's 2 mod 3, 3 mod 4 to all m; the common "prime factor ≢ 1" step of agent1 Inf*mod8·12.)
  Lean 4 core only, no axioms.
-/
import lib.InfDemo

namespace LibInfNotOne
open LibMod LibPrimePow LibWilsonC LibInfT LibBadFactor LibInfDemo

theorem pred_ne_one {m : Nat} (hm : 3 ≤ m) : m - 1 ≠ 1 := by
  obtain ⟨e, he⟩ := LibNatSub.le_ex hm
  rw [he, show 3 + e = (2 + e) + 1 by lib_nat, LibNatSub.add_sub_r]
  intro h
  have h' : (e + 1) + 1 = 0 + 1 := (show (e + 1) + 1 = 2 + e by lib_nat).trans h
  exact Nat.noConfusion (Nat.succ.inj h')

/-- q ∣ N, N + 1 = M·m ⇒ q ∤ m. -/
theorem not_dvd_mod {m q N M : Nat} (hq : Prime q) (hd : q ∣ N) (hN : N + 1 = M * m) : ¬ q ∣ m := fun hm => by
  obtain ⟨k, hk⟩ := hm
  have hf : q ∣ N + 1 := ⟨M * k, by rw [hN, hk]; lib_nat⟩
  have h1 : q ∣ 1 := LibPhiMul.dvd_cancel_add hf hd
  have := LibGcd.dvd_one' h1
  rw [this] at hq; exact Nat.lt_irrefl 1 hq.1

/-- **There are infinitely many primes not ≡ 1 mod m** (3 ≤ m). -/
theorem inf_not_one {m : Nat} (hm : 3 ≤ m) :
    ∀ B, ∃ q, Prime q ∧ B < q ∧ md m q ≠ 1 ∧ ¬ q ∣ m := fun B => by
  have hm2 : 2 ≤ m := Nat.le_of_succ_le hm
  obtain ⟨hpos, hN, hr⟩ := shape hm2 B
  have hne : md m (m * fact B - 1) ≠ 1 := by rw [hr]; exact pred_ne_one hm
  obtain ⟨q, hq, hd, h1⟩ := not_one_factor hm2 hpos hne
  exact ⟨q, hq, big_factor hq hd (Or.inr hN), h1, not_dvd_mod hq hd hN⟩

end LibInfNotOne

#print axioms LibInfNotOne.pred_ne_one
#print axioms LibInfNotOne.not_dvd_mod
#print axioms LibInfNotOne.inf_not_one
