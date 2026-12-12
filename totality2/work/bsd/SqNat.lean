/-
  bsd/SqNat.lean — T39 (goal G289e-6b): a number that is a square of a rational number is a square of an integer.
    sq_of_mul_sq      N·b² = a², b > 0 (naturals)  ⇒  N = m² for a natural m
    int_sq_of_mul_sq  N·b² = a², b ≠ 0 (integers)  ⇒  N = m² for an integer m
  (divide a, b by their gcd; b₁ ∣ a₁² with gcd(b₁, a₁) = 1 gives b₁ = 1, lib/Gcd gauss).
  Lean 4 core plus lib/Gcd, lib/Burnside (nat_cancel), bsd/CoprimeSq (pos_of_eq_mul), bsd/SqRes (PM, neg_zero).
-/
import bsd.SqRes
import bsd.CoprimeSq

namespace SqNat
open LibGcd LibInt LibBurnside SqRes

theorem sq_of_mul_sq (N a b : Nat) (hb : 0 < b) (h : N * (b * b) = a * a) : ∃ m, N = m * m := by
  cases b with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ b' =>
    obtain ⟨g, ⟨b1, hb1⟩, ⟨a1, ha1⟩, hgmax, _⟩ := bezout (b' + 1) a
    have hg : 0 < g := CoprimeSq.pos_of_eq_mul hb1
    have hcz : ∀ e, e ∣ b1 → e ∣ a1 → e = 1 := fun e ⟨k, hk⟩ ⟨m, hm⟩ => by
      have h1 : g * e ∣ b' + 1 := ⟨k, by rw [hb1, hk]; lib_nat⟩
      have h2 : g * e ∣ a := ⟨m, by rw [ha1, hm]; lib_nat⟩
      obtain ⟨q, hq⟩ := hgmax (g * e) h1 h2
      have e' : 1 * g = (e * q) * g := by rw [show (e * q) * g = g * e * q by lib_nat, ← hq]; lib_nat
      exact dvd_one' ⟨q, nat_cancel hg 1 (e * q) e'⟩
    have e1 : (N * (b1 * b1)) * (g * g) = (a1 * a1) * (g * g) := by
      have h' := h
      rw [hb1, ha1] at h'
      rw [show N * (b1 * b1) * (g * g) = N * (g * b1 * (g * b1)) by lib_nat, h']; lib_nat
    have hgg : 0 < g * g := by
      cases g with
      | zero => exact absurd hg (Nat.lt_irrefl 0)
      | succ g' => exact Nat.succ_pos _
    have e2 := nat_cancel hgg _ _ e1
    have hdiv : b1 ∣ a1 * a1 := ⟨N * b1, by rw [← e2]; lib_nat⟩
    have hba : b1 ∣ a1 := gauss hcz hdiv
    have one : b1 = 1 := hcz b1 ⟨1, by lib_nat⟩ hba
    rw [one] at e2
    exact ⟨a1, by rw [← e2]; lib_nat⟩

theorem nat_pos_of_ne {b : Int} {k : Nat} (hk : PM b k) (hb : b ≠ 0) : 0 < k := by
  cases k with
  | zero =>
    cases hk with
    | inl e => exact absurd e hb
    | inr e => exact absurd (e.trans (by lib_int)) hb
  | succ k' => exact Nat.succ_pos k'

theorem int_sq_of_mul_sq (N a b : Int) (hb : b ≠ 0) (h : N * (b * b) = a * a) : ∃ m : Int, N = m * m := by
  obtain ⟨n, hn⟩ := pm_exists N
  obtain ⟨k, hk⟩ := pm_exists b
  obtain ⟨t, ht⟩ := pm_exists a
  have hk0 := nat_pos_of_ne hk hb
  have hbb : PM (b * b) (k * k) := Or.inl (pm_sq hk)
  have hnat : n * (k * k) = t * t := pm_nat_sq hn hbb ht h
  obtain ⟨m, hm⟩ := sq_of_mul_sq n t k hk0 hnat
  cases hn with
  | inl e => exact ⟨Int.ofNat m, by rw [e, hm]; lib_int⟩
  | inr e =>
    -- N = −n and N·b² = a² ≥ 0 force n = 0
    have e2 : Int.ofNat (t * t) = -Int.ofNat (n * (k * k)) := by
      rw [← pm_sq ht, ← h, e, pm_sq hk]; lib_int
    obtain ⟨_, e3⟩ := neg_zero e2
    have hn0 : n = 0 := by
      cases LibInt.nat_mul_zero _ _ e3 with
      | inl h1 => exact h1
      | inr h1 =>
        cases LibInt.nat_mul_zero _ _ h1 with
        | inl h2 => rw [h2] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
        | inr h2 => rw [h2] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
    exact ⟨0, by rw [e, hn0]; lib_int⟩

end SqNat

#print axioms SqNat.sq_of_mul_sq
#print axioms SqNat.nat_pos_of_ne
#print axioms SqNat.int_sq_of_mul_sq
