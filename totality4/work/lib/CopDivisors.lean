/-
  lib/CopDivisors.lean — T46 shared library, cycle 311 (G3-1): divisors of a coprime product.

  cop m n (∀ e, e ∣ m → e ∣ n → e = 1), m, n > 0:
    dvd_antisymm'   a ∣ b, b ∣ a, 0 < b ⇒ a = b            (core Nat.dvd_antisymm uses propext)
    gcd_prod_left   d₁ ∣ m, d₂ ∣ n ⇒ fgcd (d₁ d₂) m = d₁
    gcd_prod_right  d₁ ∣ m, d₂ ∣ n ⇒ fgcd (d₁ d₂) n = d₂
    split_dvd       d ∣ m n ⇒ d = fgcd d m · fgcd d n
  (G3: divisor correspondence for μ(mn) = μ(m)μ(n).)
  Lean 4 core only, no axioms.
-/
import lib.CRTList
import lib.FastGcd
import lib.Order
import lib.IntRing

namespace LibCopDiv
open LibMod LibFastGcd LibCRTList

theorem dvd_antisymm' {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) (hb : 0 < b) : a = b := by
  have ha : 0 < a := by
    cases a with
    | zero =>
      obtain ⟨k, hk⟩ := h1
      rw [show 0 * k = 0 by lib_nat] at hk; rw [hk] at hb; exact absurd hb (Nat.lt_irrefl 0)
    | succ a' => exact Nat.zero_lt_succ a'
  exact Nat.le_antisymm (LibOrd.le_of_dvd' hb h1) (LibOrd.le_of_dvd' ha h2)

theorem mul_dvd_mul' {a b c d : Nat} (h1 : a ∣ b) (h2 : c ∣ d) : a * c ∣ b * d := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hk, hl]; lib_nat⟩

theorem dvd_mul_right'' {a b : Nat} (c : Nat) (h : a ∣ b) : a ∣ b * c := by
  obtain ⟨k, hk⟩ := h; exact ⟨k * c, by rw [hk]; lib_nat⟩

theorem dvd_mul_left'' {a b : Nat} (c : Nat) (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨k, hk⟩ := h; exact ⟨c * k, by rw [hk]; lib_nat⟩

/-- e ∣ m, cop m n, d₂ ∣ n ⇒ cop e d₂. -/
theorem cop_sub {m n e d₂ : Nat} (hc : cop m n) (he : e ∣ m) (hd : d₂ ∣ n) : cop e d₂ :=
  fun x hx1 hx2 => hc x (dvd_trans' hx1 he) (dvd_trans' hx2 hd)

theorem gcd_prod_left {m n d₁ d₂ : Nat} (hm : 0 < m) (hc : cop m n) (h1 : d₁ ∣ m) (h2 : d₂ ∣ n) (hd1 : 0 < d₁) :
    fgcd (d₁ * d₂) m = d₁ := by
  apply dvd_antisymm' _ (dvd_fgcd (dvd_mul_right'' d₂ (⟨1, by lib_nat⟩ : d₁ ∣ d₁)) h1) hd1
  -- g = fgcd (d₁ d₂) m is coprime to d₂, g ∣ d₂ d₁ ⇒ g ∣ d₁
  have hg1 := fgcd_dvd_left (d₁ * d₂) m
  have hg2 := fgcd_dvd_right (d₁ * d₂) m
  have hcop : cop (fgcd (d₁ * d₂) m) d₂ := cop_sub hc hg2 h2
  exact LibGcd.gauss hcop hg1

theorem cop_symm {m n : Nat} (hc : cop m n) : cop n m := fun e h1 h2 => hc e h2 h1

theorem gcd_prod_right {m n d₁ d₂ : Nat} (hn : 0 < n) (hc : cop m n) (h1 : d₁ ∣ m) (h2 : d₂ ∣ n) (hd2 : 0 < d₂) :
    fgcd (d₁ * d₂) n = d₂ := by
  rw [show d₁ * d₂ = d₂ * d₁ by lib_nat]
  exact gcd_prod_left hn (cop_symm hc) h2 h1 hd2

theorem fgcd_eq_bez {d m g : Nat} (hm : 0 < m) (h1 : g ∣ d) (h2 : g ∣ m) (h3 : ∀ e, e ∣ d → e ∣ m → e ∣ g) :
    g = fgcd d m :=
  dvd_antisymm' (dvd_fgcd h1 h2) (h3 _ (fgcd_dvd_left d m) (fgcd_dvd_right d m)) (fgcd_pos hm)

/-- **d ∣ m n ⇒ d = gcd(d, m)·gcd(d, n).** -/
theorem split_dvd {m n d : Nat} (hm : 0 < m) (hn : 0 < n) (hc : cop m n) (hd : d ∣ m * n) :
    d = fgcd d m * fgcd d n := by
  have hcop : cop (fgcd d m) (fgcd d n) := cop_sub hc (fgcd_dvd_right d m) (fgcd_dvd_right d n)
  have hprod : fgcd d m * fgcd d n ∣ d := LibGcd.coprime_mul_dvd hcop (fgcd_dvd_left d m) (fgcd_dvd_left d n)
  obtain ⟨g1, h11, h12, h13, a, b, hab⟩ := LibGcd.bezout d m
  obtain ⟨g2, h21, h22, h23, a', b', hab'⟩ := LibGcd.bezout d n
  have e1 := fgcd_eq_bez hm h11 h12 h13
  have e2 := fgcd_eq_bez hn h21 h22 h23
  -- d ∣ n g1
  have s1 : (a * Int.ofNat n) * Int.ofNat d + b * Int.ofNat (m * n) = Int.ofNat (n * g1) := by
    show _ = Int.ofNat n * Int.ofNat g1
    rw [← hab]
    show (a * Int.ofNat n) * Int.ofNat d + b * (Int.ofNat m * Int.ofNat n) = Int.ofNat n * (a * Int.ofNat d + b * Int.ofNat m)
    lib_int
  have d1 : d ∣ n * g1 := dvd_of_bezout s1 ⟨1, by lib_nat⟩ hd
  -- d ∣ g1 g2
  have s2 : (a' * Int.ofNat g1) * Int.ofNat d + b' * Int.ofNat (n * g1) = Int.ofNat (g1 * g2) := by
    show _ = Int.ofNat g1 * Int.ofNat g2
    rw [← hab']
    show (a' * Int.ofNat g1) * Int.ofNat d + b' * (Int.ofNat n * Int.ofNat g1) = Int.ofNat g1 * (a' * Int.ofNat d + b' * Int.ofNat n)
    lib_int
  have d2 : d ∣ g1 * g2 := dvd_of_bezout s2 ⟨1, by lib_nat⟩ d1
  rw [e1, e2] at d2
  exact dvd_antisymm' d2 hprod (Nat.mul_pos (fgcd_pos hm) (fgcd_pos hn))

end LibCopDiv
#print axioms LibCopDiv.gcd_prod_left
#print axioms LibCopDiv.gcd_prod_right
#print axioms LibCopDiv.split_dvd

#print axioms LibCopDiv.dvd_antisymm'
#print axioms LibCopDiv.mul_dvd_mul'
#print axioms LibCopDiv.dvd_mul_right''
#print axioms LibCopDiv.dvd_mul_left''
#print axioms LibCopDiv.cop_sub
#print axioms LibCopDiv.cop_symm
#print axioms LibCopDiv.fgcd_eq_bez
