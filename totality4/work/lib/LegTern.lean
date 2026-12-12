/-
  lib/LegTern.lean — T46 shared library (G2141, for agent2 G289f-4h-8 at large primes): the ternary obstruction
  a x² + b y² + p·c·z² = 0 at an odd prime p with p ∤ a, p ∤ c and a x² + b y² anisotropic mod p (the Hilbert symbol
  (−ab ∉ squares) case), symbolically in p — the anisotropy comes from LegAniso.aniso_tab or aniso_pm.
    int_cancel      p ≠ 0, p·K = 0 ⇒ K = 0
    tern_p          aniso (∀ x y, p ∣ a x² + b y² ⇒ p ∣ x ∧ p ∣ y), p ∤ c, a x² + b y² + p c z² = 0  ⇒  p ∣ x, y, z
    tern_p_no       with u x + v y + w z = 1: no point
    not_idv_of      a = p k + r, 0 < r < p ⇒ p ∤ a
    ex7t            x² + y² + 7·z² = 0 has no primitive point (LegAniso.ex7)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegAniso

namespace LibLegTern
open LibGcd LibNormPiA LibLocalTern LibLegAniso

theorem int_cancel {p : Nat} (hp : 0 < p) {K : Int} (h : (p : Int) * K = 0) : K = 0 := by
  have h2 := congrArg Int.natAbs h
  rw [natAbs_mul] at h2
  have h3 : K.natAbs = 0 := by
    cases hk : K.natAbs with
    | zero => rfl
    | succ n =>
      rw [hk] at h2
      cases p with
      | zero => exact absurd hp (Nat.lt_irrefl 0)
      | succ q =>
        have h4 : (q + 1) * (n + 1) = 0 := h2
        exact absurd (show (q * n + q + n) + 1 = 0 by rw [← h4]; lib_nat) (fun h => Nat.noConfusion h)
  cases K with
  | ofNat n => have : n = 0 := h3; rw [this]; rfl
  | negSucc n => exact Nat.noConfusion h3

/-- **The ternary obstruction at p.** -/
theorem tern_p {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 0 < p) {a b c : Int}
    (hA : ∀ x y : Int, IDv (p : Int) (a * (x * x) + b * (y * y)) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (hc : ¬ IDv (p : Int) c) {x y z : Int} (e : a * (x * x) + b * (y * y) + (p : Int) * c * (z * z) = 0) :
    IDv (p : Int) x ∧ IDv (p : Int) y ∧ IDv (p : Int) z := by
  have h1 : IDv (p : Int) (a * (x * x) + b * (y * y)) := ⟨-(c * (z * z)), by
    have e2 : a * (x * x) + b * (y * y) = (a * (x * x) + b * (y * y) + (p : Int) * c * (z * z)) - (p : Int) * c * (z * z) := by lib_int
    rw [e2, e]; lib_int⟩
  obtain ⟨⟨x1, hx⟩, ⟨y1, hy⟩⟩ := hA x y h1
  refine ⟨⟨x1, hx⟩, ⟨y1, hy⟩, ?_⟩
  -- p·(p·(a x1² + b y1²) + c z²) = 0
  have e3 : (p : Int) * ((p : Int) * (a * (x1 * x1) + b * (y1 * y1)) + c * (z * z)) = 0 := by
    rw [← e, hx, hy]; lib_int
  have e4 := int_cancel hp e3
  have h2 : IDv (p : Int) (c * (z * z)) := ⟨-(a * (x1 * x1) + b * (y1 * y1)), by
    have e5 : c * (z * z) = ((p : Int) * (a * (x1 * x1) + b * (y1 * y1)) + c * (z * z)) - (p : Int) * (a * (x1 * x1) + b * (y1 * y1)) := by lib_int
    rw [e5, e4]; lib_int⟩
  cases euclid_int hP h2 with
  | inl h => exact absurd h hc
  | inr h =>
    cases euclid_int hP h with
    | inl h' => exact h'
    | inr h' => exact h'

/-- **No primitive point.** -/
theorem tern_p_no {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {a b c : Int}
    (hA : ∀ x y : Int, IDv (p : Int) (a * (x * x) + b * (y * y)) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (hc : ¬ IDv (p : Int) c) {x y z u v w : Int} (huvw : u * x + v * y + w * z = 1)
    (e : a * (x * x) + b * (y * y) + (p : Int) * c * (z * z) = 0) : False := by
  obtain ⟨⟨x1, hx⟩, ⟨y1, hy⟩, ⟨z1, hz⟩⟩ := tern_p hP (Nat.lt_of_lt_of_le (by decide) hp2) hA hc e
  have e1 : (1 : Int) = (p : Int) * (u * x1 + v * y1 + w * z1) := by rw [← huvw, hx, hy, hz]; lib_int
  exact prim_contra hp2 (S := (p : Int)) (R := 0) (u := u * x1 + v * y1 + w * z1) (v := 0)
    (by rw [e1]; lib_int) ⟨1, by lib_int⟩ ⟨0, by lib_int⟩

theorem not_dvd_one {p : Nat} (hp2 : 2 ≤ p) : ¬ IDv (p : Int) 1 := fun ⟨q, hq⟩ => by
  have := congrArg Int.natAbs hq
  rw [natAbs_mul] at this
  have h1 : p ∣ 1 := ⟨q.natAbs, this⟩
  rw [dvd_one' h1] at hp2
  exact absurd hp2 (by decide)

/-- p ∤ a from an explicit remainder a = p·k + r, 0 < r < p -/
theorem not_idv_of {p r : Nat} {a k : Int} (h : a = (p : Int) * k + (r : Int)) (h0 : 0 < r) (hr : r < p) :
    ¬ IDv (p : Int) a := fun ⟨q, hq⟩ => by
  have e : (r : Int) = (p : Int) * (q - k) := by rw [show (r : Int) = a - (p : Int) * k by rw [h]; lib_int, hq]; lib_int
  have e2 := congrArg Int.natAbs e
  rw [natAbs_mul] at e2
  have e3 : r = p * (q - k).natAbs := e2
  cases hk : (q - k).natAbs with
  | zero => rw [hk] at e3; rw [e3] at h0; exact Nat.lt_irrefl 0 (by rw [show p * 0 = 0 by lib_nat] at h0; exact h0)
  | succ n =>
    rw [hk] at e3
    have : p ≤ r := by rw [e3]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos n)
    exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr this)

/-- x² + y² + 7z² = 0 has no primitive point -/
theorem ex7t {x y z u v w : Int} (huvw : u * x + v * y + w * z = 1)
    (e : 1 * (x * x) + 1 * (y * y) + ((7 : Nat) : Int) * 1 * (z * z) = 0) : False :=
  tern_p_no (p := 7) (LibPrimeTest.isPrimeB_sound (by decide)) (by decide) (a := 1) (b := 1) (c := 1)
    (fun _ _ h => ex7 h) (not_dvd_one (by decide)) huvw e

end LibLegTern

#print axioms LibLegTern.int_cancel
#print axioms LibLegTern.tern_p
#print axioms LibLegTern.tern_p_no
#print axioms LibLegTern.not_dvd_one
#print axioms LibLegTern.not_idv_of
#print axioms LibLegTern.ex7t
