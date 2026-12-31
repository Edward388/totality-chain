/-
  bsd/GaussPrimary.lean — T39 goal BB-1m (primary Gaussian integers, the normalisation of the Hecke character of E32):
  call x + y i primary when y is even and x + y = 1 mod 4 (x + y i = 1 mod 2 + 2i). Then
    - primary numbers are closed under multiplication (prim_mul): with y_k = 2c_k, x_k + y_k = 1 + 4w_k the product
      (x1 x2 - y1 y2) + (x1 y2 + x2 y1) i has the sum (x1 + y1)(x2 + y2) - 2 y1 y2 = 1 mod 4;
    - every a + b i of odd norm a^2 + b^2 has a primary associate among a + b i, i(a + b i), -(a + b i), -i(a + b i)
      (prim_exists), and no two of these associates are primary (prim_unique).
  So psi(a + b i) = the primary associate defines a multiplicative function on Gaussian integers of odd norm, and by
  bsd/ApPrimary a_p(E32) = psi(pi) + conj(psi(pi)) at every p = 1 mod 4 (pi above p).
    odd4       an odd integer is 1 + 4w or -(1 + 4w')
    prim_mul, prim_exists, prim_unique
  Lean 4 core plus bsd/ApFermat. Proofs by hand.
-/
import bsd.ApFermat

namespace GaussPrimary
open LibInt

/-- **An odd integer 2t + 1 is 1 + 4w or -(1 + 4w).** -/
theorem odd4 (t : Int) : ∃ w : Int, 2 * t + 1 = 1 + 4 * w ∨ 2 * t + 1 = -(1 + 4 * w) := by
  obtain ⟨w, hw⟩ := ApFermat.int_parity t
  cases hw with
  | inl h => exact ⟨w, Or.inl (by rw [h]; lib_int)⟩
  | inr h => exact ⟨-w - 1, Or.inr (by rw [h]; lib_int)⟩

/-- **The product of primary Gaussian integers is primary.** -/
theorem prim_mul (x1 y1 c1 w1 x2 y2 c2 w2 : Int) (hy1 : y1 = 2 * c1) (hs1 : x1 + y1 = 1 + 4 * w1)
    (hy2 : y2 = 2 * c2) (hs2 : x2 + y2 = 1 + 4 * w2) :
    x1 * y2 + x2 * y1 = 2 * (x1 * c2 + x2 * c1) ∧
    (x1 * x2 - y1 * y2) + (x1 * y2 + x2 * y1) = 1 + 4 * (w1 + w2 + 4 * w1 * w2 - 2 * c1 * c2) := by
  have hx1 : x1 = 1 + 4 * w1 - y1 := by rw [← hs1]; lib_int
  have hx2 : x2 = 1 + 4 * w2 - y2 := by rw [← hs2]; lib_int
  refine ⟨?_, ?_⟩
  · rw [hy1, hy2]
    lib_int
  · rw [hx1, hx2, hy1, hy2]
    lib_int

theorem even_sq (c : Int) : (2 * c) * (2 * c) = 2 * (2 * (c * c)) := by lib_int

/-- **Every Gaussian integer of odd norm has a primary associate.** -/
theorem prim_exists (a b n : Int) (h : a * a + b * b = 2 * n + 1) :
    ∃ x y c w : Int, ((x = a ∧ y = b) ∨ (x = -b ∧ y = a) ∨ (x = -a ∧ y = -b) ∨ (x = b ∧ y = -a)) ∧
      y = 2 * c ∧ x + y = 1 + 4 * w := by
  obtain ⟨a1, ha⟩ := ApFermat.int_parity a
  obtain ⟨b1, hb⟩ := ApFermat.int_parity b
  cases ha with
  | inl ha =>
    cases hb with
    | inl hb =>
      exfalso
      rw [ha, hb] at h
      refine ApTwoSq.odd_ne (n - 2 * (a1 * a1 + b1 * b1)) ?_
      have e : 2 * (n - 2 * (a1 * a1 + b1 * b1)) + 1 = (2 * n + 1) - (2 * a1 * (2 * a1) + 2 * b1 * (2 * b1)) := by lib_int
      rw [e, ← h]
      generalize 2 * a1 * (2 * a1) + 2 * b1 * (2 * b1) = s
      lib_int
    | inr hb =>
      obtain ⟨w, hw⟩ := odd4 (b1 - a1)
      have es : b - a = 2 * (b1 - a1) + 1 := by rw [ha, hb]; lib_int
      cases hw with
      | inl hw =>
        refine ⟨b, -a, -a1, w, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by rw [ha]; lib_int, ?_⟩
        have e : b + -a = b - a := by lib_int
        rw [e, es, hw]
      | inr hw =>
        refine ⟨-b, a, a1, w, Or.inr (Or.inl ⟨rfl, rfl⟩), ha, ?_⟩
        have e : -b + a = -(b - a) := by lib_int
        rw [e, es, hw]
        lib_int
  | inr ha =>
    cases hb with
    | inl hb =>
      obtain ⟨w, hw⟩ := odd4 (a1 + b1)
      have es : a + b = 2 * (a1 + b1) + 1 := by rw [ha, hb]; lib_int
      cases hw with
      | inl hw =>
        refine ⟨a, b, b1, w, Or.inl ⟨rfl, rfl⟩, hb, ?_⟩
        rw [es, hw]
      | inr hw =>
        refine ⟨-a, -b, -b1, w, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by rw [hb]; lib_int, ?_⟩
        have e : -a + -b = -(a + b) := by lib_int
        rw [e, es, hw]
        lib_int
    | inr hb =>
      exfalso
      rw [ha, hb] at h
      refine ApTwoSq.odd_ne (n - (2 * (a1 * a1 + a1 + b1 * b1 + b1) + 1)) ?_
      have e : 2 * (n - (2 * (a1 * a1 + a1 + b1 * b1 + b1) + 1)) + 1
          = (2 * n + 1) - ((2 * a1 + 1) * (2 * a1 + 1) + (2 * b1 + 1) * (2 * b1 + 1)) := by lib_int
      rw [e, ← h]
      generalize (2 * a1 + 1) * (2 * a1 + 1) + (2 * b1 + 1) * (2 * b1 + 1) = s
      lib_int

/-- **No two associates are primary: x + y i primary excludes -(x + y i), i(x + y i) and -i(x + y i).** -/
theorem prim_unique (x y c w : Int) (hy : y = 2 * c) (hs : x + y = 1 + 4 * w) :
    (∀ c' w' : Int, -y = 2 * c' → -x + -y = 1 + 4 * w' → False) ∧
    (∀ c' w' : Int, x = 2 * c' → -y + x = 1 + 4 * w' → False) ∧
    (∀ c' w' : Int, -x = 2 * c' → y + -x = 1 + 4 * w' → False) := by
  refine ⟨fun c' w' _ h2 => ?_, fun c' w' h1 _ => ?_, fun c' w' h1 _ => ?_⟩
  · have z : Int.ofNat (1 + 1) * (2 * (w + w') + 1) = 0 := by
      show (2 : Int) * (2 * (w + w') + 1) = 0
      have e : (2 : Int) * (2 * (w + w') + 1) = (1 + 4 * w) + (1 + 4 * w') - ((x + y) + (-x + -y)) := by lib_int
      rw [e, ← hs, ← h2]
      generalize x + y = s
      generalize -x + -y = r
      lib_int
    exact ApTwoSq.odd_ne _ (TwoSqInt.mul_cancel 1 _ z)
  · refine ApTwoSq.odd_ne (2 * w - c' - c) ?_
    have e : 2 * (2 * w - c' - c) + 1 = (1 + 4 * w) - (x + y) + (x - 2 * c') + (y - 2 * c) := by lib_int
    rw [e, ← hs, h1, hy]
    lib_int
  · refine ApTwoSq.odd_ne (2 * w + c' - c) ?_
    have e : 2 * (2 * w + c' - c) + 1 = (1 + 4 * w) - (x + y) + (y - 2 * c) - (-x - 2 * c') := by lib_int
    have e2 : -x - 2 * c' = 0 := by rw [h1]; lib_int
    rw [e, ← hs, e2, hy]
    lib_int

end GaussPrimary

#print axioms GaussPrimary.odd4
#print axioms GaussPrimary.prim_mul
#print axioms GaussPrimary.even_sq
#print axioms GaussPrimary.prim_exists
#print axioms GaussPrimary.prim_unique
