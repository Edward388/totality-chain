/-
  lib/Vieta3.lean — T46 shared library, cycle 3: factor theorem / Vieta for cubics (over an integral domain).
  (REQUESTS.md: agent2, needed for the descent exact sequence)

  K a commutative ring without zero divisors (DetChain.NoZD K), f(t) = t³ + c₂t² + c₁t + c₀,
  if distinct x₁, x₂, x₃ are all roots then
      c₂ = −(x₁+x₂+x₃),   c₁ = x₁x₂ + x₁x₃ + x₂x₃,   c₀ = −x₁x₂x₃           (vieta3)
  and f(t) = (t−x₁)(t−x₂)(t−x₃) holds for all t (factor3).
  Bonus, quadratics: two distinct roots ⇒ c₁ = −(x₁+x₂), c₀ = x₁x₂ (vieta2).
  Tools: sub_zero_eq (a − b = 0 ⇒ a = b), sub_ne_zero, cancel_left (a ≠ 0, ab = 0 ⇒ b = 0).
  All ring identities via `lib_ring` (lib/RingTac).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibVieta
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- Value of a monic cubic. -/
def cubic (c2 c1 c0 t : R) : R :=
  K.add (K.add (K.add (pw K t 3) (K.mul c2 (pw K t 2))) (K.mul c1 t)) c0

/-- Value of a monic quadratic. -/
def quad (c1 c0 t : R) : R := K.add (K.add (pw K t 2) (K.mul c1 t)) c0

theorem sub_zero_eq (a b : R) (h : sub K a b = K.zero) : a = b := by
  have e : a = K.add (sub K a b) b := by lib_ring
  rw [e, h, K.zero_add]

theorem sub_ne_zero (a b : R) (h : a ≠ b) : sub K a b ≠ K.zero := fun h' => h (sub_zero_eq K a b h')

theorem cancel_left (hK : NoZD K) (a b : R) (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  cases hK a b h with
  | inl h1 => exact absurd h1 ha
  | inr h2 => exact h2

theorem eq_zero_of (a b : R) (e : a = b) (hb : b = K.zero) : a = K.zero := e.trans hb

/-- Difference at two roots: f(x) − f(y) = (x − y)·g(x, y). -/
theorem cubic_diff (c2 c1 c0 x y : R) :
    sub K (cubic K c2 c1 c0 x) (cubic K c2 c1 c0 y)
      = K.mul (sub K x y)
          (K.add (K.add (K.add (K.add (K.mul x x) (K.mul x y)) (K.mul y y)) (K.mul c2 (K.add x y))) c1) := by
  unfold cubic; lib_ring

/-- **Vieta (cubic).** -/
theorem vieta3 (hK : NoZD K) (c2 c1 c0 x1 x2 x3 : R)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (f1 : cubic K c2 c1 c0 x1 = K.zero) (f2 : cubic K c2 c1 c0 x2 = K.zero) (f3 : cubic K c2 c1 c0 x3 = K.zero) :
    c2 = K.neg (K.add (K.add x1 x2) x3)
    ∧ c1 = K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3)
    ∧ c0 = K.neg (K.mul (K.mul x1 x2) x3) := by
  have zz : sub K K.zero K.zero = K.zero := by lib_ring
  -- g₁₂ = 0, g₁₃ = 0
  have g12 := cancel_left K hK _ _ (sub_ne_zero K _ _ h12)
    (((cubic_diff K c2 c1 c0 x1 x2).symm.trans (by rw [f1, f2])).trans zz)
  have g13 := cancel_left K hK _ _ (sub_ne_zero K _ _ h13)
    (((cubic_diff K c2 c1 c0 x1 x3).symm.trans (by rw [f1, f3])).trans zz)
  -- s = c₂ + (x₁+x₂+x₃) = 0
  have es : K.mul (sub K x2 x3) (K.add c2 (K.add (K.add x1 x2) x3))
      = sub K (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul c2 (K.add x1 x2))) c1)
              (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x3)) (K.mul x3 x3)) (K.mul c2 (K.add x1 x3))) c1) := by
    lib_ring
  rw [g12, g13, zz] at es
  have hs := cancel_left K hK _ _ (sub_ne_zero K _ _ h23) es
  -- t = c₁ − e₂ = 0
  have et : sub K c1 (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3))
      = sub K (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul c2 (K.add x1 x2))) c1)
              (K.mul (K.add c2 (K.add (K.add x1 x2) x3)) (K.add x1 x2)) := by
    lib_ring
  rw [g12, hs, zero_mul' K, zz] at et
  -- c₀ + e₃ = 0
  have eu : K.add c0 (K.mul (K.mul x1 x2) x3)
      = sub K (sub K (cubic K c2 c1 c0 x1) (K.mul (K.add c2 (K.add (K.add x1 x2) x3)) (pw K x1 2)))
              (K.mul (sub K c1 (K.add (K.add (K.mul x1 x2) (K.mul x1 x3)) (K.mul x2 x3))) x1) := by
    unfold cubic; lib_ring
  rw [f1, hs, et, zero_mul' K, zero_mul' K, zz, zz] at eu
  refine ⟨neg_unique K _ _ hs, sub_zero_eq K _ _ et, neg_unique K _ _ eu⟩

/-- **Factor theorem (cubic).** If the three roots are distinct then f(t) = (t − x₁)(t − x₂)(t − x₃). -/
theorem factor3 (hK : NoZD K) (c2 c1 c0 x1 x2 x3 : R)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (f1 : cubic K c2 c1 c0 x1 = K.zero) (f2 : cubic K c2 c1 c0 x2 = K.zero) (f3 : cubic K c2 c1 c0 x3 = K.zero)
    (t : R) : cubic K c2 c1 c0 t = K.mul (K.mul (sub K t x1) (sub K t x2)) (sub K t x3) := by
  have ⟨e2, e1, e0⟩ := vieta3 K hK c2 c1 c0 x1 x2 x3 h12 h13 h23 f1 f2 f3
  unfold cubic; rw [e2, e1, e0]; lib_ring

/-- **Vieta (quadratic).** -/
theorem vieta2 (hK : NoZD K) (c1 c0 x1 x2 : R) (h12 : x1 ≠ x2)
    (f1 : quad K c1 c0 x1 = K.zero) (f2 : quad K c1 c0 x2 = K.zero) :
    c1 = K.neg (K.add x1 x2) ∧ c0 = K.mul x1 x2 := by
  have zz : sub K K.zero K.zero = K.zero := by lib_ring
  have ed : K.mul (sub K x1 x2) (K.add c1 (K.add x1 x2)) = sub K (quad K c1 c0 x1) (quad K c1 c0 x2) := by
    unfold quad; lib_ring
  rw [f1, f2, zz] at ed
  have hs := cancel_left K hK _ _ (sub_ne_zero K _ _ h12) ed
  have eu : sub K c0 (K.mul x1 x2) = sub K (quad K c1 c0 x1) (K.mul (K.add c1 (K.add x1 x2)) x1) := by
    unfold quad; lib_ring
  rw [f1, hs, zero_mul' K, zz] at eu
  exact ⟨neg_unique K _ _ hs, sub_zero_eq K _ _ eu⟩

end LibVieta

#print axioms LibVieta.vieta3
#print axioms LibVieta.factor3
#print axioms LibVieta.vieta2
#print axioms LibVieta.cubic_diff

#print axioms LibVieta.sub_zero_eq
#print axioms LibVieta.sub_ne_zero
#print axioms LibVieta.cancel_left
#print axioms LibVieta.eq_zero_of
