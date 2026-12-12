/-
  hodge/FamIndec2.lean — T41 cycle 1159 (goal G749c, piece K3): the units t_i = 1 + 14i of Z/14p for a prime p with
  gcd(14, p) = 1 and the unique index i₀ < p with p ∣ 1 + 14i₀:
    mod_zero     p ∣ n  ⇒  n % p = 0
    idx_unique   p ∣ 1 + 14i, i < p  ⇒  i = i₀
    cop_coset    k < p, k ≠ i₀  ⇒  gcd(1 + 14k, p) = 1
    unit_t       i < p, i ≠ i₀  ⇒  gcd(1 + 14i, 14p) = 1
  (hand divisibility: GcdHand, UnitMul, APPair1, LibGcd.gauss, PermSum.inj_mod).

  Lean 4 core plus hodge/FamIndec1, hodge/UnitMul, lib/Gcd.
-/
import hodge.FamIndec1
import hodge.UnitMul
import lib.Gcd

namespace FamIndec2
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp

theorem mod_zero (p n : Nat) (hp : 0 < p) (h : p ∣ n) : n % p = 0 := by
  have ⟨c, hc⟩ := h
  have e : n = 0 + c * p := by rw [hc]; lib_nat
  rw [e, add_mul_mod' _ _ hp]
  exact mod_lt' 0 p hp

theorem idx_unique (p i i0 : Nat) (hp : 0 < p) (h14 : Nat.gcd 14 p = 1) (hi : i < p) (hi0 : i0 < p)
    (h : p ∣ 1 + 14 * i) (h0 : p ∣ 1 + 14 * i0) : i = i0 := by
  have a := mod_zero p _ hp h
  have b := mod_zero p _ hp h0
  cases Nat.lt_or_ge i i0 with
  | inl hlt =>
    have ⟨d, hd⟩ := LibGcd.le_dest hlt
    -- i0 = (i + 1) + d
    exfalso
    apply inj_mod p 14 1 i (d + 1) hp h14 (Nat.succ_pos d)
    · rw [show i + (d + 1) = i + 1 + d by lib_nat, ← hd]; exact hi0
    · rw [a, show i + (d + 1) = i + 1 + d by lib_nat, ← hd, b]
  | inr hge =>
    cases Nat.lt_or_ge i0 i with
    | inl hlt =>
      have ⟨d, hd⟩ := LibGcd.le_dest hlt
      exfalso
      apply inj_mod p 14 1 i0 (d + 1) hp h14 (Nat.succ_pos d)
      · rw [show i0 + (d + 1) = i0 + 1 + d by lib_nat, ← hd]; exact hi
      · rw [b, show i0 + (d + 1) = i0 + 1 + d by lib_nat, ← hd, a]
    | inr hge' => exact Nat.le_antisymm hge' hge

theorem gcd_one_of (t n : Nat) (h : ∀ d, d ∣ t → d ∣ n → d = 1) : Nat.gcd t n = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := UnitMul.gcd_dvd t n
  exact h _ ⟨i, hi⟩ ⟨j, hj⟩

theorem cop_coset (p k i0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hk : k < p) (hi0 : i0 < p) (h0 : p ∣ 1 + 14 * i0) (hne : k ≠ i0) : Nat.gcd (1 + 14 * k) p = 1 := by
  apply gcd_one_of
  intro d hd1 hd2
  cases hpr d hd2 with
  | inl e => exact e
  | inr e =>
    rw [e] at hd1
    exact absurd (idx_unique p k i0 hp h14 hk hi0 hd1 h0) hne

theorem dvd_one_of (d i : Nat) (h1 : d ∣ 14) (h2 : d ∣ 1 + 14 * i) : d = 1 := by
  have a := LibGcd.idv_lin (LibGcd.idv_of_nat h2) (LibGcd.idv_of_nat h1) 1 (-(Int.ofNat i))
  have e : (1 : Int) * Int.ofNat (1 + 14 * i) + -(Int.ofNat i) * Int.ofNat 14 = Int.ofNat 1 := by
    show (1 : Int) * Int.ofNat (1 + 14 * i) + -(Int.ofNat i) * Int.ofNat 14 = Int.ofNat 1
    rw [show Int.ofNat (1 + 14 * i) = Int.ofNat 1 + Int.ofNat 14 * Int.ofNat i from rfl]
    lib_int
  rw [e] at a
  exact LibGcd.dvd_one' (LibGcd.idv_nat a)

theorem unit_t (p i i0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hi : i < p) (hi0 : i0 < p) (h0 : p ∣ 1 + 14 * i0) (hne : i ≠ i0) : Nat.gcd (1 + 14 * i) (14 * p) = 1 := by
  apply gcd_one_of
  intro d hd1 hd2
  -- q = gcd d p is 1 or p
  have ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := UnitMul.gcd_dvd d p
  cases hpr (Nat.gcd d p) ⟨b, hb⟩ with
  | inr e =>
    rw [e] at ha
    exact absurd (idx_unique p i i0 hp h14 hi hi0 (LibGcd.dvd_trans' ⟨a, ha⟩ hd1) h0) hne
  | inl e =>
    have hc : ∀ f, f ∣ d → f ∣ p → f = 1 := by
      intro f hf1 hf2
      have ⟨c, hc⟩ := APPair1.dvd_gcd f d p (let ⟨u, hu⟩ := hf1; ⟨u, hu⟩) (let ⟨u, hu⟩ := hf2; ⟨u, hu⟩)
      rw [e] at hc
      exact UnitMul.one_of_dvd_one f c hc
    have h14d : d ∣ 14 := LibGcd.gauss hc (by rw [show 14 * p = 14 * p from rfl]; exact hd2)
    exact dvd_one_of d i h14d hd1

end FamIndec2

#print axioms FamIndec2.mod_zero
#print axioms FamIndec2.idx_unique
#print axioms FamIndec2.gcd_one_of
#print axioms FamIndec2.cop_coset
#print axioms FamIndec2.dvd_one_of
#print axioms FamIndec2.unit_t
