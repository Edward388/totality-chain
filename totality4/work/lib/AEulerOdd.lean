/-
  lib/AEulerOdd.lean — T46 shared library (for agent1/agent2 (Euler's theorem on odd perfect numbers)):
    mod4_cases     x = 4u, 4u+1, 4u+2 or 4u+3
    n0             4a ≠ 4z + 2
    n1             a·b = 4z + 2, b odd  ⇒  a = 4y + 2
    n2             a·b = 4z + 2  ⇒  a or b is odd
    odd_of_dvd     a ∣ n, n odd ⇒ a odd
    euler_odd      n odd, σ(n) ≡ 2 (mod 4)  ⇒  n = p^e m² with p prime, p ≡ e ≡ 1 (mod 4), p ∤ m
    euler_odd_perfect   n odd perfect  ⇒  n = p^e m² with p prime, p ≡ e ≡ 1 (mod 4), p ∤ m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaOddSq

namespace LibAEulerOdd
open DetChain LibInt LibARSPos LibADconvGe

theorem mod4_cases (x : Nat) : ∃ u, x = 4 * u ∨ x = 4 * u + 1 ∨ x = 4 * u + 2 ∨ x = 4 * u + 3 := by
  have h := LibMod.spec 4 x
  have hl := LibMod.md_lt (n := 4) (by decide) x
  refine ⟨LibMod.dv 4 x, ?_⟩
  cases hm : LibMod.md 4 x with
  | zero => rw [hm] at h; exact Or.inl h
  | succ j =>
    cases j with
    | zero => rw [hm] at h; exact Or.inr (Or.inl h)
    | succ j =>
      cases j with
      | zero => rw [hm] at h; exact Or.inr (Or.inr (Or.inl h))
      | succ j =>
        cases j with
        | zero => rw [hm] at h; exact Or.inr (Or.inr (Or.inr h))
        | succ j => rw [hm] at hl; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))) (Nat.not_lt_zero j)

theorem n0 (a z : Nat) : 4 * a ≠ 4 * z + 2 := fun h => by
  have h1 : 2 * (2 * a) = 2 * (2 * z + 1) := by
    have e1 : 2 * (2 * a) = 4 * a := by generalize a = A; lib_nat
    have e2 : 2 * (2 * z + 1) = 4 * z + 2 := by generalize z = Z; lib_nat
    rw [e1, e2]; exact h
  exact LibAPerfect.odd_ne_even z a (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h1).symm

theorem n1 {a b z w : Nat} (h : a * b = 4 * z + 2) (hb : b = 2 * w + 1) : ∃ y, a = 4 * y + 2 := by
  cases LibASigmaOddSq.parity a with
  | inr ha =>
    obtain ⟨c, hc⟩ := ha
    exfalso
    have e : a * b = 2 * (2 * c * w + c + w) + 1 := by rw [hc, hb]; generalize c = C; generalize w = W; lib_nat
    exact LibAPerfect.odd_ne_even _ (2 * z + 1) (e.symm.trans (h.trans (by generalize z = Z; lib_nat)))
  | inl ha =>
    obtain ⟨c, hc⟩ := ha
    cases LibASigmaOddSq.parity c with
    | inl hc2 =>
      obtain ⟨d, hd⟩ := hc2
      exfalso
      exact n0 (d * b) z ((by rw [hc, hd]; generalize d = D; generalize b = B; lib_nat : 4 * (d * b) = a * b).trans h)
    | inr hc2 =>
      obtain ⟨d, hd⟩ := hc2
      exact ⟨d, by rw [hc, hd]; generalize d = D; lib_nat⟩

theorem n2 {a b z : Nat} (h : a * b = 4 * z + 2) : (∃ w, a = 2 * w + 1) ∨ (∃ w, b = 2 * w + 1) := by
  cases LibASigmaOddSq.parity a with
  | inr ha => exact Or.inl ha
  | inl ha =>
    cases LibASigmaOddSq.parity b with
    | inr hb => exact Or.inr hb
    | inl hb =>
      obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
      exact absurd ((by rw [hc, hd]; generalize c = C; generalize d = D; lib_nat : 4 * (c * d) = a * b).trans h) (n0 _ z)

theorem odd_of_dvd {a n : Nat} (hodd : ¬ 2 ∣ n) (h : a ∣ n) : ¬ 2 ∣ a := fun h2 => hodd (LibGcd.dvd_trans' h2 h)

/-- **Euler's theorem on odd numbers with σ(n) ≡ 2 (mod 4).** -/
theorem euler_odd : ∀ N n, n ≤ N → 0 < n → ¬ 2 ∣ n → ∀ z, LibDivFun.sig intR 1 n = ((4 * z + 2 : Nat) : Int) →
    ∃ p e m R t, LibPrimePow.Prime p ∧ p = 4 * R + 1 ∧ e = 4 * t + 1 ∧ ¬ p ∣ m ∧ n = p ^ e * (m * m)
  | 0, n, hN, hn, _, _, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hodd, z, hz => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      exfalso
      have h1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      have hs1 := LibAFusionSigmaK.sigk_geo LibMultUnique.prime2 1 0
      rw [Nat.pow_zero] at hs1
      rw [h1, hs1] at hz
      have : Nat.succ 0 = Nat.succ (4 * z + 1) := Int.ofNat.inj hz
      exact Nat.noConfusion (Nat.succ.inj this)
    | inr h2 =>
      obtain ⟨q, f, r, hq, he, hr, hr0, hlt⟩ := LibMultUnique.split_one h2
      have hqodd : ¬ 2 ∣ q := odd_of_dvd hodd ⟨q ^ f * r, by rw [he]; show q ^ f * q * r = _; generalize q ^ f = A; generalize r = B; generalize q = Q; lib_nat⟩
      have hrodd : ¬ 2 ∣ r := odd_of_dvd hodd ⟨q ^ (f + 1), by rw [he]; exact Nat.mul_comm _ _⟩
      have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
      rw [he, LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos hq0 _) hr0 (LibPrimePow.cop_pow hq hr _)] at hz
      obtain ⟨s1, hs1⟩ := LibASigmaSub.sig_nn 1 (q ^ (f + 1))
      obtain ⟨s2, hs2⟩ := LibASigmaSub.sig_nn 1 r
      rw [hs1, hs2] at hz
      have hE : s1 * s2 = 4 * z + 2 := Int.ofNat.inj hz
      have hq4 : (∃ R, q = 4 * R + 1) ∨ (∃ R, q = 4 * R + 3) := by
        obtain ⟨u, hu⟩ := mod4_cases q
        cases hu with
        | inl h => exact absurd ⟨2 * u, by rw [h]; generalize u = U; lib_nat⟩ hqodd
        | inr h => cases h with
          | inl h => exact Or.inl ⟨u, h⟩
          | inr h => cases h with
            | inl h => exact absurd ⟨2 * u + 1, by rw [h]; generalize u = U; lib_nat⟩ hqodd
            | inr h => exact Or.inr ⟨u, h⟩
      cases LibASigmaOddSq.parity s2 with
      | inr hs2o =>
        obtain ⟨w, hw⟩ := hs2o
        obtain ⟨m, hm⟩ := LibASigmaOddSq.sig_odd_sq r r (Nat.le_refl r) hr0 hrodd
          ⟨(w : Int), ⟨w, rfl⟩, by rw [hs2, hw]; show 2 * (w : Int) + 1 = _; generalize (w : Int) = W; lib_int⟩
        obtain ⟨y, hy⟩ := n1 hE hw
        have hqm : ¬ q ∣ m := fun h => hr (by rw [hm]; exact LibGcd.dvd_mul_right' h m)
        cases hq4 with
        | inr hq3 =>
          exfalso
          obtain ⟨R, hR⟩ := hq3
          cases LibASigmaOddSq.parity (f + 1) with
          | inl hfe =>
            obtain ⟨j, hj⟩ := hfe
            rw [hj] at hs1
            obtain ⟨Z, ⟨Zn, hZn⟩, eZ⟩ := LibASigmaMod4.sig_m43_even hq hR j
            rw [hs1, hZn] at eZ
            have e1 : s1 = 2 * (2 * Zn) + 1 := Int.ofNat.inj (eZ.trans (by
              show 1 + 4 * (Zn : Int) = 2 * (2 * (Zn : Int)) + 1; generalize (Zn : Int) = X; lib_int))
            exact LibAPerfect.odd_ne_even (2 * Zn) (2 * y + 1) (e1.symm.trans (hy.trans (by generalize y = Y; lib_nat)))
          | inr hfo =>
            obtain ⟨j, hj⟩ := hfo
            rw [hj] at hs1
            obtain ⟨Z, ⟨Zn, hZn⟩, eZ⟩ := LibASigmaMod4.sig_m43_odd hq hR j
            rw [hs1, hZn] at eZ
            have e1 : s1 = 4 * Zn := Int.ofNat.inj eZ
            exact n0 Zn y (e1.symm.trans hy)
        | inl hq1 =>
          obtain ⟨R, hR⟩ := hq1
          obtain ⟨Z, ⟨Zn, hZn⟩, eZ⟩ := LibASigmaMod4.sig_m41 hq hR (f + 1)
          rw [hs1, hZn] at eZ
          have e1 : s1 = f + 1 + 1 + 4 * Zn := Int.ofNat.inj eZ
          obtain ⟨t, ht⟩ := mod4_cases f
          cases ht with
          | inl ht => exact ⟨q, f + 1, m, R, t, hq, hR, by rw [ht], hqm, by rw [he, hm]⟩
          | inr ht =>
            exfalso
            cases ht with
            | inl ht =>
              rw [ht] at e1
              exact LibAPerfect.odd_ne_even (2 * (t + Zn) + 1) (2 * y + 1)
                ((by generalize t = T; generalize Zn = U; lib_nat : 2 * (2 * (t + Zn) + 1) + 1 = 4 * t + 1 + 1 + 1 + 4 * Zn).trans
                  (e1.symm.trans (hy.trans (by generalize y = Y; lib_nat))))
            | inr ht =>
              cases ht with
              | inl ht =>
                rw [ht] at e1
                exact n0 (t + Zn + 1) y ((by generalize t = T; generalize Zn = U; lib_nat :
                  4 * (t + Zn + 1) = 4 * t + 2 + 1 + 1 + 4 * Zn).trans (e1.symm.trans hy))
              | inr ht =>
                rw [ht] at e1
                exact LibAPerfect.odd_ne_even (2 * (t + Zn + 1)) (2 * y + 1)
                  ((by generalize t = T; generalize Zn = U; lib_nat : 2 * (2 * (t + Zn + 1)) + 1 = 4 * t + 3 + 1 + 1 + 4 * Zn).trans
                    (e1.symm.trans (hy.trans (by generalize y = Y; lib_nat))))
      | inl hs2e =>
        obtain ⟨w, hw⟩ := hs2e
        have hs1o : ∃ v, s1 = 2 * v + 1 := by
          cases n2 hE with
          | inl h => exact h
          | inr h =>
            obtain ⟨w', hw'⟩ := h
            exact absurd (hw'.symm.trans hw) (LibAPerfect.odd_ne_even w' w)
        obtain ⟨v, hv⟩ := hs1o
        obtain ⟨y, hy⟩ := n1 ((Nat.mul_comm s2 s1).trans hE) hv
        obtain ⟨p, e, m', R, t, hp, hpR, het, hpm, hr'⟩ :=
          euler_odd N r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hr0 hrodd y (by rw [hs2, hy])
        cases LibASigmaOddSq.parity (f + 1) with
        | inr hfo =>
          exfalso
          obtain ⟨j, hj⟩ := hfo
          obtain ⟨Z1, ⟨Zn, hZn⟩, e1⟩ := LibASigmaParity.sig_odd_pp hq hqodd 1 (f + 1)
          rw [hs1, hZn, hj] at e1
          have e2 : s1 = 2 * (j + 1 + Zn) := Int.ofNat.inj (e1.trans (by
            show ((2 * j + 1 + 1 : Nat) : Int) + 2 * (Zn : Int) = ((2 * (j + 1 + Zn) : Nat) : Int)
            show 2 * (j : Int) + 1 + 1 + 2 * (Zn : Int) = 2 * ((j : Int) + 1 + (Zn : Int))
            generalize (j : Int) = J; generalize (Zn : Int) = U; lib_int))
          exact LibAPerfect.odd_ne_even v (j + 1 + Zn) (hv.symm.trans e2)
        | inl hfe =>
          obtain ⟨g, hg⟩ := hfe
          have hpq : p ≠ q := fun h => hr (by
            rw [hr', het, ← h]
            exact ⟨p ^ (4 * t) * (m' * m'), by
              show p ^ (4 * t) * p * (m' * m') = p * (p ^ (4 * t) * (m' * m'))
              generalize p ^ (4 * t) = A; generalize m' * m' = B; generalize p = P; lib_nat⟩)
          refine ⟨p, e, q ^ g * m', R, t, hp, hpR, het, fun h => ?_, ?_⟩
          · cases LibGcd.euclid_prime hp.2 h with
            | inl h' => exact hpq (LibPhiFact.prime_dvd_pow hp hq g h')
            | inr h' => exact hpm h'
          · rw [he, hr', hg, show 2 * g = g + g by generalize g = G; lib_nat, LibAOddPerfectSq.pow_add' q g g]
            generalize q ^ g = A; generalize p ^ e = B; generalize m' = M; lib_nat

/-- **Euler: an odd perfect number is p^e m² with p ≡ e ≡ 1 (mod 4), p ∤ m.** -/
theorem euler_odd_perfect {n : Nat} (hn : 0 < n) (hodd : ¬ 2 ∣ n) (hp : LibDivFun.sig intR 1 n = 2 * (n : Int)) :
    ∃ p e m R t, LibPrimePow.Prime p ∧ p = 4 * R + 1 ∧ e = 4 * t + 1 ∧ ¬ p ∣ m ∧ n = p ^ e * (m * m) := by
  obtain ⟨z, hz⟩ : ∃ z, n = 2 * z + 1 := by
    cases LibASigmaOddSq.parity n with
    | inl h => obtain ⟨c, hc⟩ := h; exact absurd ⟨c, hc⟩ hodd
    | inr h => exact h
  refine euler_odd n n (Nat.le_refl n) hn hodd z ?_
  rw [hp, hz]; show 2 * (2 * (z : Int) + 1) = 4 * (z : Int) + 2; generalize (z : Int) = Z; lib_int

end LibAEulerOdd

#print axioms LibAEulerOdd.mod4_cases
#print axioms LibAEulerOdd.n0
#print axioms LibAEulerOdd.n1
#print axioms LibAEulerOdd.n2
#print axioms LibAEulerOdd.odd_of_dvd
#print axioms LibAEulerOdd.euler_odd
#print axioms LibAEulerOdd.euler_odd_perfect
