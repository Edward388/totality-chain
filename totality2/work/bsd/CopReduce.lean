/-
  bsd/CopReduce.lean — T39 (goal G289e-6d): a square value of a binary quartic at (X₀, Z₀), X₀ ≠ 0, gives a square
  value at a coprime pair (X, Z) with a Bezout relation u·X + v·Z = 1.
    Q4 c X Z          c₀X⁴ + c₁X³Z + c₂X²Z² + c₃XZ³ + c₄Z⁴
    q4_scale          Q4(gX, gZ) = g⁴·Q4(X, Z)
    pm_split          A = ±m, m = g·c  ⇒  A = g·A₁ and every a·c is a′·A₁
    int_cancel        g ≠ 0, g·A = g·B ⇒ A = B
    cop_reduce        W² = Q4(X₀, Z₀), X₀ = ±(x₀ + 1)  ⇒  ∃ X Z y u v, u·X + v·Z = 1 ∧ y² = Q4(X, Z)
  (divide by g = gcd(|X₀|, |Z₀|); g² ∣ |W| from (g²)² ∣ W², bsd/SqDvd).
  Lean 4 core plus lib/Gcd (bezout), lib/Burnside (nat_cancel), bsd/SqRes (PM, pm_exists, pm_nat_sq, pm_sq, neg_zero),
  bsd/SqDvd, bsd/CoprimeSq (pos_of_eq_mul).
-/
import bsd.SqRes
import bsd.SqDvd
import bsd.CoprimeSq
import lib.Order

namespace CopReduce
open LibGcd LibInt LibBurnside SqRes

def Q4 (c0 c1 c2 c3 c4 X Z : Int) : Int :=
  c0 * X * X * X * X + c1 * X * X * X * Z + c2 * X * X * Z * Z + c3 * X * Z * Z * Z + c4 * Z * Z * Z * Z

theorem q4_scale (c0 c1 c2 c3 c4 G X Z : Int) :
    Q4 c0 c1 c2 c3 c4 (G * X) (G * Z) = G * G * (G * G * Q4 c0 c1 c2 c3 c4 X Z) := by
  unfold Q4; lib_int

theorem pm_split {A : Int} {m g c : Nat} (h : PM A m) (hm : m = g * c) :
    ∃ A1 : Int, A = Int.ofNat g * A1 ∧ ∀ a : Int, ∃ a' : Int, a' * A1 = a * Int.ofNat c := by
  cases h with
  | inl e =>
    refine ⟨Int.ofNat c, ?_, fun a => ⟨a, rfl⟩⟩
    rw [e, hm]; show Int.ofNat (g * c) = Int.ofNat g * Int.ofNat c; lib_int
  | inr e =>
    refine ⟨-Int.ofNat c, ?_, fun a => ⟨-a, by lib_int⟩⟩
    rw [e, hm]; show -Int.ofNat (g * c) = Int.ofNat g * -Int.ofNat c; lib_int

theorem int_cancel {G A B : Int} (hG : G ≠ 0) (h : G * A = G * B) : A = B := by
  have e : G * (A - B) = 0 := by
    have e1 : G * (A - B) = G * A - G * B := by lib_int
    rw [e1, h]; lib_int
  cases int_noZD G (A - B) e with
  | inl h0 => exact absurd h0 hG
  | inr h0 =>
    have h0' : A - B = 0 := h0
    calc A = (A - B) + B := by lib_int
      _ = 0 + B := by rw [h0']
      _ = B := by lib_int

theorem ofNat_ne_zero {g : Nat} (hg : 0 < g) : Int.ofNat g ≠ 0 := by
  intro h
  cases g with
  | zero => exact Nat.lt_irrefl 0 hg
  | succ k => exact Nat.noConfusion (Int.ofNat.inj h)

theorem nat_pos_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := LibOrd.pos_mul ha hb

/-- **Reduction to a coprime pair.** -/
theorem cop_reduce (c0 c1 c2 c3 c4 X0 Z0 W : Int) (x0 : Nat) (hx : PM X0 (x0 + 1))
    (h : W * W = Q4 c0 c1 c2 c3 c4 X0 Z0) :
    ∃ X Z y u v : Int, u * X + v * Z = 1 ∧ y * y = Q4 c0 c1 c2 c3 c4 X Z := by
  obtain ⟨z0, hz⟩ := pm_exists Z0
  obtain ⟨g, ⟨x1, hx1⟩, ⟨z1, hz1⟩, _, a, b, hab⟩ := bezout (x0 + 1) z0
  have hg : 0 < g := CoprimeSq.pos_of_eq_mul hx1
  have hG : Int.ofNat g ≠ 0 := ofNat_ne_zero hg
  obtain ⟨X1, hX1, hu⟩ := pm_split hx hx1
  obtain ⟨Z1, hZ1, hv⟩ := pm_split hz hz1
  obtain ⟨u, hu'⟩ := hu a
  obtain ⟨v, hv'⟩ := hv b
  -- u·X₁ + v·Z₁ = 1
  have hb1 : Int.ofNat g * (a * Int.ofNat x1 + b * Int.ofNat z1) = Int.ofNat g * 1 := by
    have e : Int.ofNat g * (a * Int.ofNat x1 + b * Int.ofNat z1)
        = a * Int.ofNat (g * x1) + b * Int.ofNat (g * z1) := by lib_int
    rw [e, ← hx1, ← hz1, hab]; lib_int
  have huv : u * X1 + v * Z1 = 1 := by
    rw [hu', hv']; exact int_cancel hG hb1
  -- W² = g⁴·Q4(X₁, Z₁)
  have hq : W * W = Int.ofNat g * Int.ofNat g * (Int.ofNat g * Int.ofNat g * Q4 c0 c1 c2 c3 c4 X1 Z1) := by
    rw [h, hX1, hZ1, q4_scale]
  obtain ⟨w, hw⟩ := pm_exists W
  obtain ⟨q, hqq⟩ := pm_exists (Q4 c0 c1 c2 c3 c4 X1 Z1)
  have hA : PM (Int.ofNat g * Int.ofNat g) (g * g) := Or.inl (by lib_int)
  have hB : PM (Int.ofNat g * Int.ofNat g * Q4 c0 c1 c2 c3 c4 X1 Z1) (g * g * q) := pm_mul hA hqq
  have hn : (g * g) * (g * g * q) = w * w := pm_nat_sq hA hB hw hq.symm
  have hd : (g * g) * (g * g) ∣ w * w := ⟨q, by rw [← hn]; lib_nat⟩
  obtain ⟨y1, hy1⟩ := SqDvd.dvd_of_sq_dvd (g * g) w hd
  have hgg : 0 < (g * g) * (g * g) := nat_pos_mul (nat_pos_mul hg hg) (nat_pos_mul hg hg)
  have hqy : q = y1 * y1 := by
    have e : q * ((g * g) * (g * g)) = (y1 * y1) * ((g * g) * (g * g)) := by
      have e1 : q * ((g * g) * (g * g)) = (g * g) * (g * g * q) := by lib_nat
      rw [e1, hn, hy1]; lib_nat
    exact nat_cancel hgg _ _ e
  cases hqq with
  | inl e =>
    refine ⟨X1, Z1, Int.ofNat y1, u, v, huv, ?_⟩
    rw [e, hqy]; lib_int
  | inr e =>
    -- W² = −g⁴q forces q = 0
    have e2 : Int.ofNat (w * w) = -Int.ofNat (g * g * (g * g * q)) := by
      rw [← pm_sq hw, hq, e]; lib_int
    obtain ⟨_, e3⟩ := neg_zero e2
    have hq0 : q = 0 := by
      cases nat_mul_zero _ _ e3 with
      | inl h1 =>
        cases nat_mul_zero _ _ h1 with
        | inl h2 => rw [h2] at hg; exact absurd hg (Nat.lt_irrefl 0)
        | inr h2 => rw [h2] at hg; exact absurd hg (Nat.lt_irrefl 0)
      | inr h1 =>
        cases nat_mul_zero _ _ h1 with
        | inl h2 =>
          cases nat_mul_zero _ _ h2 with
          | inl h3 => rw [h3] at hg; exact absurd hg (Nat.lt_irrefl 0)
          | inr h3 => rw [h3] at hg; exact absurd hg (Nat.lt_irrefl 0)
        | inr h2 => exact h2
    refine ⟨X1, Z1, 0, u, v, huv, ?_⟩
    rw [e, hq0]; lib_int

end CopReduce

#print axioms CopReduce.q4_scale
#print axioms CopReduce.pm_split
#print axioms CopReduce.int_cancel
#print axioms CopReduce.ofNat_ne_zero
#print axioms CopReduce.nat_pos_mul
#print axioms CopReduce.cop_reduce
