/-
  lang/Deuring — T43, cycle 108: supersingular ⇔ inert for the two CM curves (Deuring's criterion, both directions).

  p = 2k + 3 prime, a_p = −S with S = Σ_{𝔽_p} χ(x³ − x), resp. ψ(1) = Σ_{𝔽_p} χ(x³ + 1).
    big_sq, not_div   a ≠ 0, a² + c b² = p ⇒ p ∤ 2a          (|a| < p)
    deuring_i         p | S  ⇔  p ≡ 3 (mod 4)                 (y² = x³ − x; split: S = −2a, a odd, a² + b² = p)
    deuring_omega     p | ψ(1)  ⇔  p ≡ 2 (mod 3), p > 3        (y² = x³ + 1; split: ψ(1) = −2a, a ≡ 1 (mod 3), a² + 3b² = p)
  The reduction is supersingular (a_p ≡ 0 mod p) exactly at the primes inert in the CM field — the GL2 statement whose
  GL1 side is the splitting law of ℚ(i), ℚ(√−3) (GaussSplit, Eisen).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.EveryPrime3

namespace Deuring

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem succ_add_ne (a X : Nat) (h : a + (X + 1) = a) : False :=
  Nat.not_succ_le_self (a + X) (by
    show Nat.succ (a + X) ≤ a + X
    rw [show Nat.succ (a + X) = a + (X + 1) from rfl, h]; exact Nat.le_add_right a X)

theorem big_sq (k n m : Nat) (h : (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * (n + 1) + m = 2 * k + 1 + 1 + 1) : False :=
  succ_add_ne (2 * k + 1 + 1 + 1) (4 * k * k + 10 * k + 5 + (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * n + m) (by
    rw [show (2 * k + 1 + 1 + 1) + (4 * k * k + 10 * k + 5 + (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * n + m + 1)
        = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * (n + 1) + m by lib_nat]
    exact h)

/-- **p ∤ 2a when a ≠ 0 and a² + c b² = p.** -/
theorem not_div (k c : Nat) (a b q : Int) (ha : a ≠ 0) (hab : a * a + Int.ofNat c * (b * b) = Int.ofNat (2 * k + 1 + 1 + 1))
    (hq : -(2 * a) = Int.ofNat (2 * k + 1 + 1 + 1) * q) : False := by
  have hP : Int.ofNat (2 * k + 1 + 1 + 1) = 2 * (Int.ofNat k + 1) + 1 := by show 2 * Int.ofNat k + 1 + 1 + 1 = _; lib_int
  match GaussInt.int_even_odd q with
  | Or.inr ⟨q', hq'⟩ =>
    exact GaussInt.int_odd_ne_even (2 * (Int.ofNat k + 1) * q' + Int.ofNat k + 1 + q') (-a)
      (by rw [show 2 * -a = -(2 * a) by lib_int, hq, hq', hP]; lib_int)
  | Or.inl ⟨q', hq'⟩ =>
    have ha' : a = -(Int.ofNat (2 * k + 1 + 1 + 1) * q') :=
      FinPrimary.two_cancel _ _ (by
        calc 2 * a = -(-(2 * a)) := by lib_int
          _ = 2 * -(Int.ofNat (2 * k + 1 + 1 + 1) * q') := by rw [hq, hq']; lib_int)
    match FinCubicSign.sq_nn q', FinCubicSign.sq_nn b with
    | ⟨0, h0⟩, _ => exact ha (by rw [ha', HasseDavenport.sq_zero q' h0]; lib_int)
    | ⟨n + 1, hn⟩, ⟨nb, hnb⟩ =>
      apply big_sq k n (c * nb)
      apply Int.ofNat.inj
      show Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) * (Int.ofNat n + 1) + Int.ofNat c * Int.ofNat nb = _
      have : q' * q' = Int.ofNat n + 1 := hn
      calc Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) * (Int.ofNat n + 1) + Int.ofNat c * Int.ofNat nb
          = Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) * (q' * q') + Int.ofNat c * (b * b) := by rw [this, hnb]
        _ = a * a + Int.ofNat c * (b * b) := by rw [ha']; lib_int
        _ = _ := hab


/-- **Deuring for y² = x³ − x: p | a_p ⇔ p ≡ 3 (mod 4).** -/
theorem deuring_i (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) :
    (∃ q : Int, sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k) = Int.ofNat (2 * k + 1 + 1 + 1) * q)
      ↔ ∃ j, k = 2 * j := by
  constructor
  · intro ⟨q, hq⟩
    cases EveryPrime.nat_even_odd k with
    | inl h => exact h
    | inr h =>
      exfalso
      match h with
      | ⟨j, hj⟩ =>
        subst hj
        match SignCM3.ap_primary j hpr with
        | ⟨a, b, hab, ⟨⟨e, he⟩, ⟨t, ht⟩⟩, hS⟩ =>
          have he' : b = 2 * e := he
          have ht' : a + b - 1 = 4 * t := ht
          have hS' : -sumK LibInt.intR (fun x => QChar.chi (2 * j + 1) (CMInert.cub (ring (2 * (2 * j + 1) + 1 + 1)) x)) (ConicSum.L (2 * j + 1)) = 2 * a := hS
          have ha : a ≠ 0 := fun h0 => GaussInt.int_odd_ne_even (2 * t - e) 0 (by
            calc 2 * (2 * t - e) + 1 = (a + b - 1) - b + 1 := by rw [ht', he']; lib_int
              _ = a := by lib_int
              _ = 2 * 0 := by rw [h0]; lib_int)
          generalize sumK LibInt.intR (fun x => QChar.chi (2 * j + 1) (CMInert.cub (ring (2 * (2 * j + 1) + 1 + 1)) x)) (ConicSum.L (2 * j + 1)) = S at hq hS'
          exact not_div (2 * j + 1) 1 a b q ha (by show a * a + 1 * (b * b) = _; rw [← hab]; lib_int) (by rw [← hS', hq]; lib_int)
  · intro ⟨j, hj⟩
    subst hj
    exact ⟨0, by rw [InertFq.s1_inert j hpr]; lib_int⟩

/-- **Deuring for y² = x³ + 1: p | a_p ⇔ p ≡ 2 (mod 3)** (p = 2k + 3 > 3). -/
theorem deuring_omega (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) (hk : 1 ≤ k) :
    (∃ q : Int, CubicJacob.psi k (ring (2 * k + 1 + 1)).one = Int.ofNat (2 * k + 1 + 1 + 1) * q) ↔ ∃ t, k = 3 * t + 1 := by
  constructor
  · intro ⟨q, hq⟩
    cases EveryPrime3.nat_mod3 k with
    | inl h =>
      exfalso
      match h with
      | ⟨t, ht⟩ =>
        cases hpr 3 ⟨2 * t + 1, by rw [ht]; lib_nat⟩ with
        | inl e => exact Nat.noConfusion (Nat.succ.inj (show (2 : Nat) + 1 = 0 + 1 from e))
        | inr e =>
          have e' : 2 * k = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e.symm))
          cases k with
          | zero => exact Nat.not_succ_le_zero 0 hk
          | succ k' => exact Nat.noConfusion (show 2 * k' + 1 + 1 = 0 from e')
    | inr h =>
      cases h with
      | inl h => exact h
      | inr h =>
        exfalso
        match h with
        | ⟨t, ht⟩ =>
          subst ht
          match CubicSign.cubic_exact (3 * t + 2) hpr (2 * t + 2) (by lib_nat) with
          | ⟨a, b, hab, ⟨u, hu⟩, hS⟩ =>
            have hS' : -CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one = 2 * a := hS
            have ha : a ≠ 0 := fun h0 => CubicSuper.three_ne_one (-u) (by
              calc 3 * -u = -(3 * u) := by lib_int
                _ = -(a - 1) := by rw [hu]
                _ = 1 := by rw [h0]; lib_int)
            generalize CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one = S at hq hS'
            exact not_div (3 * t + 2) 3 a b q ha hab (by rw [← hS', hq]; lib_int)
  · intro ⟨t, ht⟩
    subst ht
    exact ⟨0, by rw [SexticFamily.psi_inert (3 * t + 1) hpr (4 * t + 3) (by lib_nat)]; lib_int⟩

end Deuring

#print axioms Deuring.succ_add_ne
#print axioms Deuring.big_sq
#print axioms Deuring.not_div
#print axioms Deuring.deuring_i
#print axioms Deuring.deuring_omega
