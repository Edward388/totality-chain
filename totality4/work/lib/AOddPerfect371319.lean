/-
  lib/AOddPerfect371319.lean — T46 shared library (no perfect number of the form 3^a 7^b 13^c 19^d):
    last_even     Euler shape on [3, 7, 13, 19]: the exponent of 19 (≡ 3 mod 4) is even
    d_zero        3^a 7^b 13^c 19^d perfect  ⇒  d = 0
                  (D = σ(19^(2m)) is prime to 2, 7 (order 6), 13 (order 12) and 19, so D = 3^u;
                   18 · 3^u + 1 = 19^(2m+1) forces u = 0 (AExp193), hence m = 0)
    not_perfect_371319   then Sylvester (three prime factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect37
import lib.AExp193

namespace LibAOddPerfect371319
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibAOddPerfect357 LibASigOrdPar LibAOddPerfect371117
  LibAOddPerfect37

theorem p19 : LibPrimePow.Prime 19 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem no7_sig19 (j S : Nat) (hS : LibDivFun.sig intR 1 (19 ^ (2 * j)) = (S : Int)) : ¬ 7 ∣ S :=
  no_dvd_sig_even (P := 18) (N := 2) p19 (by decide) (by decide) (by decide) j S hS

theorem no13_sig19 (j S : Nat) (hS : LibDivFun.sig intR 1 (19 ^ (2 * j)) = (S : Int)) : ¬ 13 ∣ S :=
  no_dvd_sig_even (P := 18) (N := 5) p19 (by decide) (by decide) (by decide) j S hS

def K4 (a b c d : Nat) : List (Nat × Nat) := [(2, a), (6, b), (12, c), (18, d)]

theorem nvalK (a b c d : Nat) : nval (K4 a b c d) = 3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d)) := by
  show 3 ^ a * (7 ^ b * (13 ^ c * (19 ^ d * 1))) = _; rw [Nat.mul_one]

theorem last_even (c d : Nat) (h : eulerP [(12, c), (18, d)]) : ∃ m, d = 2 * m := by
  cases h with
  | inl hs => exact hs.2.1
  | inr hs =>
    obtain ⟨_, he⟩ := euler3 4 rfl hs.2
    exact he.elim

theorem d_zero (a b c d : Nat)
    (h : LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d))) = 2 * ((3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d)) : Nat) : Int)) :
    d = 0 := by
  have hp : primesP (K4 a b c d) := ⟨LibASigOrdPar.p3, LibAOddPerfect357.p7, p13, p19, trivial⟩
  have hd : distinctP (K4 a b c d) :=
    ⟨⟨(by decide : (6 : Nat) ≠ 2), (by decide : (12 : Nat) ≠ 2), (by decide : (18 : Nat) ≠ 2), trivial⟩,
     ⟨(by decide : (12 : Nat) ≠ 6), (by decide : (18 : Nat) ≠ 6), trivial⟩, ⟨(by decide : (18 : Nat) ≠ 12), trivial⟩,
     trivial, trivial⟩
  have ho : oddsP (K4 a b c d) := ⟨⟨1, rfl⟩, ⟨3, rfl⟩, ⟨6, rfl⟩, ⟨9, rfl⟩, trivial⟩
  rw [← nvalK] at h
  have he := euler_form _ hp hd ho h
  have he2 := (euler3 0 rfl he).2
  have he3 := (euler3 1 rfl he2).2
  obtain ⟨m, hm⟩ := last_even c d he3
  obtain ⟨S, hS⟩ := sig_nat (nval (K4 a b c d))
  have hS2 : S = 2 * nval (K4 a b c d) := by rw [hS] at h; exact Int.ofNat.inj h
  obtain ⟨A, S1, _, h1, e1⟩ := sig_split _ _ hp hd S hS
  obtain ⟨B, S2, _, h2, e2⟩ := sig_split _ _ hp.2 hd.2 S1 h1
  obtain ⟨C, S3, _, h3, e3⟩ := sig_split _ _ hp.2.2 hd.2.2 S2 h2
  obtain ⟨D, S4, hD, _, e4⟩ := sig_split _ _ hp.2.2.2 hd.2.2.2 S3 h3
  have hD' : LibDivFun.sig intR 1 (19 ^ (2 * m)) = (D : Int) := by rw [← hm]; exact hD
  have hdiv : D ∣ 3 ^ a * (2 * (7 ^ b * (13 ^ c * 19 ^ d))) := ⟨A * (B * (C * S4)), by
    have := hS2.symm.trans (e1.trans (by rw [e2, e3, e4]))
    rw [nvalK] at this
    rw [show 3 ^ a * (2 * (7 ^ b * (13 ^ c * 19 ^ d))) = 2 * (3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d))) by
      generalize 3 ^ a = X; generalize 7 ^ b = Y; generalize 13 ^ c = Z; generalize 19 ^ d = W; lib_nat, this]
    generalize A = u; generalize B = v; generalize C = w; generalize D = x; generalize S4 = t; lib_nat⟩
  have hodd : ¬ 2 ∣ D := by
    cases sig_par p19 (not2 (P := 18) ⟨9, rfl⟩) (2 * m) D hD' with
    | inl hh => obtain ⟨u, hu⟩ := hh.2; exact not_dvd_of_mod 2 (by decide) (by decide) (by decide) ⟨u, hu⟩
    | inr hh => obtain ⟨u, hu⟩ := hh.1; exact absurd hu (fun e => two_ne_odd m u e)
  have hcl := closed_nat p19 (2 * m) D hD'
  have n19 : ¬ 19 ∣ D := fun ⟨k, hk⟩ => by
    rw [hk] at hcl
    exact mod_ne 19 (r := 1) (s := 0) (by decide) (by decide) (by decide) (18 * k) (19 ^ (2 * m))
      ((by lib_nat : 19 * (18 * k) + 1 = 18 * (19 * k) + 1).trans hcl)
  have hcop : ∀ e, e ∣ D → e ∣ 2 * (7 ^ b * (13 ^ c * 19 ^ d)) → e = 1 :=
    LibCRTList.cop_mul (fun e h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 hodd 1 e (by
        show e ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
      (LibCRTList.cop_mul (cop_of_not_dvd LibAOddPerfect357.p7 (no7_sig19 m D hD') b)
        (LibCRTList.cop_mul (cop_of_not_dvd p13 (no13_sig19 m D hD') c) (cop_of_not_dvd p19 n19 d)))
  obtain ⟨u, _, hu⟩ := LibMobiusPow.dvd_prime_pow LibASigOrdPar.p3 a D (LibGcd.gauss hcop hdiv)
  have e19 : 19 ^ (2 * m + 1) = 18 * 3 ^ u + 1 := by
    show 19 ^ (2 * m) * 19 = _; rw [Nat.mul_comm, ← hcl, hu]
  have hu0 := LibAExp193.u_eq0 u _ e19
  rw [hu0] at e19
  cases m with
  | zero => exact hm
  | succ m =>
    have e : 19 ^ (2 * (m + 1) + 1) = 6859 * 19 ^ (2 * m) + 0 := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by lib_nat, LibAPowCycle.pow_add_n]
      generalize 19 ^ (2 * m) = X; show X * (1 * 19 * 19 * 19) = _; lib_nat
    exact absurd (e.symm.trans e19) (mod_ne 6859 (r := 0) (s := 19) (by decide) (by decide) (by decide) _ 0)

/-- **No number 3^a 7^b 13^c 19^d is perfect.** -/
theorem not_perfect_371319 (a b c d : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d))) ≠ 2 * ((3 ^ a * (7 ^ b * (13 ^ c * 19 ^ d)) : Nat) : Int) :=
  fun h => by
    have hd := d_zero a b c d h
    subst hd
    have e : 3 ^ a * (7 ^ b * (13 ^ c * 19 ^ 0)) = 3 ^ a * (7 ^ b * 13 ^ c) := by
      rw [show 13 ^ c * 19 ^ 0 = 13 ^ c from Nat.mul_one _]
    rw [e] at h
    exact LibANoOddPerfect3.no_odd_perfect3 LibASigOrdPar.p3 LibAOddPerfect357.p7 p13 (by decide) (by decide)
      (by decide) a b c h

end LibAOddPerfect371319

#print axioms LibAOddPerfect371319.last_even
#print axioms LibAOddPerfect371319.d_zero
#print axioms LibAOddPerfect371319.not_perfect_371319

#print axioms LibAOddPerfect371319.p19
#print axioms LibAOddPerfect371319.no7_sig19
#print axioms LibAOddPerfect371319.no13_sig19
#print axioms LibAOddPerfect371319.nvalK
