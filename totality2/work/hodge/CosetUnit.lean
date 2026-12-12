/-
  hodge/CosetUnit.lean — T41 cycle 1914 (goal G862c, step 2a): FamIndec2 for the coset ρ·H, ρ coprime to 14:
  for a prime p with gcd(14, p) = 1 and the unique j₀ < p with p ∣ ρ + 14j₀,
    idx_unique_r   p ∣ ρ + 14i, i < p  ⇒  i = j₀
    cop_coset_r    k < p, k ≠ j₀  ⇒  gcd(ρ + 14k, p) = 1
    dvd_one_of_r   d ∣ 14, d ∣ ρ + 14i, gcd(ρ, 14) = 1  ⇒  d = 1
    unit_tr        i < p, i ≠ j₀  ⇒  gcd(ρ + 14i, 14p) = 1
  so t_j = ρ + 14j (j ≠ j₀) are units of 14p, the summation range of CosetAvg.coset_omit.

  Lean 4 core plus hodge/FamIndec2; no axioms.
-/
import hodge.FamIndec2

namespace CosetUnit
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamIndec2

theorem idx_unique_r (p ρ i i0 : Nat) (hp : 0 < p) (h14 : Nat.gcd 14 p = 1) (hi : i < p) (hi0 : i0 < p)
    (h : p ∣ ρ + 14 * i) (h0 : p ∣ ρ + 14 * i0) : i = i0 := by
  have a := mod_zero p _ hp h
  have b := mod_zero p _ hp h0
  cases Nat.lt_or_ge i i0 with
  | inl hlt =>
    have ⟨d, hd⟩ := LibGcd.le_dest hlt
    -- i0 = (i + 1) + d
    exfalso
    apply inj_mod p 14 ρ i (d + 1) hp h14 (Nat.succ_pos d)
    · rw [show i + (d + 1) = i + 1 + d by lib_nat, ← hd]; exact hi0
    · rw [a, show i + (d + 1) = i + 1 + d by lib_nat, ← hd, b]
  | inr hge =>
    cases Nat.lt_or_ge i0 i with
    | inl hlt =>
      have ⟨d, hd⟩ := LibGcd.le_dest hlt
      exfalso
      apply inj_mod p 14 ρ i0 (d + 1) hp h14 (Nat.succ_pos d)
      · rw [show i0 + (d + 1) = i0 + 1 + d by lib_nat, ← hd]; exact hi
      · rw [b, show i0 + (d + 1) = i0 + 1 + d by lib_nat, ← hd, a]
    | inr hge' => exact Nat.le_antisymm hge' hge

theorem cop_coset_r (p ρ k i0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hk : k < p) (hi0 : i0 < p) (h0 : p ∣ ρ + 14 * i0) (hne : k ≠ i0) : Nat.gcd (ρ + 14 * k) p = 1 := by
  apply FamIndec2.gcd_one_of
  intro d hd1 hd2
  cases hpr d hd2 with
  | inl e => exact e
  | inr e =>
    rw [e] at hd1
    exact absurd (idx_unique_r p ρ k i0 hp h14 hk hi0 hd1 h0) hne

theorem dvd_one_of_r (ρ d i : Nat) (hρ : Nat.gcd ρ 14 = 1) (h1 : d ∣ 14) (h2 : d ∣ ρ + 14 * i) : d = 1 := by
  have a := LibGcd.idv_lin (LibGcd.idv_of_nat h2) (LibGcd.idv_of_nat h1) 1 (-(Int.ofNat i))
  have e : (1 : Int) * Int.ofNat (ρ + 14 * i) + -(Int.ofNat i) * Int.ofNat 14 = Int.ofNat ρ := by
    show (1 : Int) * Int.ofNat (ρ + 14 * i) + -(Int.ofNat i) * Int.ofNat 14 = Int.ofNat ρ
    rw [show Int.ofNat (ρ + 14 * i) = Int.ofNat ρ + Int.ofNat 14 * Int.ofNat i from rfl]
    lib_int
  rw [e] at a
  have ⟨c, hc⟩ := LibGcd.idv_nat a
  have ⟨e1, he1⟩ := APPair1.dvd_gcd d ρ 14 ⟨c, hc⟩ (let ⟨u, hu⟩ := h1; ⟨u, hu⟩)
  rw [hρ] at he1
  exact UnitMul.one_of_dvd_one d e1 he1

theorem unit_tr (p ρ i i0 : Nat) (hρ : Nat.gcd ρ 14 = 1) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hi : i < p) (hi0 : i0 < p) (h0 : p ∣ ρ + 14 * i0) (hne : i ≠ i0) : Nat.gcd (ρ + 14 * i) (14 * p) = 1 := by
  apply FamIndec2.gcd_one_of
  intro d hd1 hd2
  -- q = gcd d p is 1 or p
  have ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := UnitMul.gcd_dvd d p
  cases hpr (Nat.gcd d p) ⟨b, hb⟩ with
  | inr e =>
    rw [e] at ha
    exact absurd (idx_unique_r p ρ i i0 hp h14 hi hi0 (LibGcd.dvd_trans' ⟨a, ha⟩ hd1) h0) hne
  | inl e =>
    have hc : ∀ f, f ∣ d → f ∣ p → f = 1 := by
      intro f hf1 hf2
      have ⟨c, hc⟩ := APPair1.dvd_gcd f d p (let ⟨u, hu⟩ := hf1; ⟨u, hu⟩) (let ⟨u, hu⟩ := hf2; ⟨u, hu⟩)
      rw [e] at hc
      exact UnitMul.one_of_dvd_one f c hc
    have h14d : d ∣ 14 := LibGcd.gauss hc (by rw [show 14 * p = 14 * p from rfl]; exact hd2)
    exact dvd_one_of_r ρ d i hρ h14d hd1

end CosetUnit

#print axioms CosetUnit.idx_unique_r
#print axioms CosetUnit.cop_coset_r
#print axioms CosetUnit.dvd_one_of_r
#print axioms CosetUnit.unit_tr
