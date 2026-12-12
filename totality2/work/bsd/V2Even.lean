/-
  bsd/V2Even.lean — T39 (goal G906a3-3a, n = 2·odd): the 2-adic halving step on E_n when v₂(n) = 1.
  In the integer model x = u/d², y = v/d³ (u, d not both even), v² = u(u² − n²d⁴), the doubling numerator
  N = u² + n²d⁴ satisfies one of
      N odd;     N = 4·(odd) and 4 ∣ v;     N = 8·(odd) and 8 ∣ v,
  so again v₂(N) < 1 + v₂(v) and the 2-part of the denominator strictly grows under doubling
  (with bsd/V2Odd: every squarefree n). (The scan a2_strict found failures only for 8 ∣ n.)
    two_mul_eq_zero   2z = 0 ⇒ z = 0          cancel2   2a = 2b ⇒ a = b
    even_of_sq        v² = 2X ⇒ v even         half      (2w)² = 2(2X) ⇒ w² = X
    core              the trichotomy for v² = u(u² − 4(2m+1)²), u even
    num_cases_even    the trichotomy above
  Lean 4 core plus bsd/V2Odd.
-/
import bsd.V2Odd

namespace V2Even
open V2Odd

theorem two_mul_eq_zero (z : Int) (h : 2 * z = 0) : z = 0 := by
  cases z with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ k =>
      have e : 2 * Int.ofNat (k + 1) = Int.ofNat (2 * k + 1 + 1) := by
        show 2 * Int.ofNat (k + 1) = Int.ofNat (2 * k + 1 + 1); lib_int
      rw [e] at h
      have h' : Int.ofNat (2 * k + 1 + 1) = Int.ofNat 0 := h
      exact Nat.noConfusion (Int.ofNat.inj h')
  | negSucc m =>
    have e : 2 * Int.negSucc m = Int.negSucc (2 * m + 1) := by
      rw [show Int.negSucc m = -Int.ofNat (m + 1) from rfl,
        show Int.negSucc (2 * m + 1) = -Int.ofNat (2 * m + 1 + 1) from rfl]
      lib_int
    rw [e] at h
    exact Int.noConfusion h

theorem cancel2 (a b : Int) (h : 2 * a = 2 * b) : a = b := by
  have h0 : 2 * (a - b) = 0 := by
    rw [show 2 * (a - b) = 2 * a - 2 * b by lib_int, h]; lib_int
  have z := two_mul_eq_zero _ h0
  calc a = (a - b) + b := by lib_int
    _ = 0 + b := by rw [z]
    _ = b := by lib_int

theorem even_of_sq (v X : Int) (h : v * v = 2 * X) : ∃ w, v = 2 * w := by
  obtain ⟨w, hw⟩ := ipar v
  cases hw with
  | inl e => exact ⟨w, e⟩
  | inr e =>
    subst e
    exact (i_odd_even (2 * w * w + 2 * w) X
      (by rw [show 2 * (2 * w * w + 2 * w) + 1 = (2 * w + 1) * (2 * w + 1) by lib_int, h])).elim

theorem half (w X : Int) (h : (2 * w) * (2 * w) = 2 * (2 * X)) : w * w = X :=
  cancel2 _ _ (cancel2 _ _ (by rw [show 2 * (2 * (w * w)) = (2 * w) * (2 * w) by lib_int]; exact h))

set_option maxHeartbeats 0 in
/-- The trichotomy for v² = u(u² − 4q²), q = 2m + 1 odd, u even (small identities only). -/
theorem core (m u v : Int) (hv : v * v = u * (u * u - 4 * (2 * m + 1) * (2 * m + 1))) (a : Int) (hu : u = 2 * a) :
    ((∃ K, u * u + 4 * (2 * m + 1) * (2 * m + 1) = 4 * (2 * K + 1)) ∧ ∃ w, v = 4 * w) ∨
      ((∃ K, u * u + 4 * (2 * m + 1) * (2 * m + 1) = 8 * (2 * K + 1)) ∧ ∃ w, v = 8 * w) := by
  subst hu
  obtain ⟨e, he⟩ := ipar a
  cases he with
  | inl ha =>
    subst ha
    refine Or.inl ⟨⟨2 * e * e + 2 * m * m + 2 * m, by lib_int⟩, ?_⟩
    obtain ⟨v1, hv1⟩ := even_of_sq v (8 * e * (4 * e * e - (2 * m + 1) * (2 * m + 1))) (by rw [hv]; lib_int)
    subst hv1
    have h1 := half v1 (4 * e * (4 * e * e - (2 * m + 1) * (2 * m + 1))) (by rw [hv]; lib_int)
    obtain ⟨v2, hv2⟩ := even_of_sq v1 (2 * e * (4 * e * e - (2 * m + 1) * (2 * m + 1))) (by rw [h1]; lib_int)
    exact ⟨v2, by rw [hv2]; lib_int⟩
  | inr ha =>
    subst ha
    refine Or.inr ⟨⟨e * e + e + m * m + m, by lib_int⟩, ?_⟩
    obtain ⟨v1, hv1⟩ := even_of_sq v (16 * ((2 * e + 1) * (e * e + e - m * m - m))) (by rw [hv]; lib_int)
    subst hv1
    have h1 := half v1 (8 * ((2 * e + 1) * (e * e + e - m * m - m))) (by rw [hv]; lib_int)
    obtain ⟨v2, hv2⟩ := even_of_sq v1 (4 * ((2 * e + 1) * (e * e + e - m * m - m))) (by rw [h1]; lib_int)
    subst hv2
    have h2 := half v2 (2 * ((2 * e + 1) * (e * e + e - m * m - m))) (by rw [h1]; lib_int)
    obtain ⟨v3, hv3⟩ := even_of_sq v2 ((2 * e + 1) * (e * e + e - m * m - m)) (by rw [h2])
    exact ⟨v3, by rw [hv3]; lib_int⟩

set_option maxHeartbeats 0 in
theorem num_cases_even (u d c v : Int) (hcop : ∀ a b, u = 2 * a → d = 2 * b → False)
    (hv : v * v = u * (u * u - (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * (d * d * (d * d)))) :
    (∃ K, u * u + (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * (d * d * (d * d)) = 2 * K + 1) ∨
      ((∃ K, u * u + (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * (d * d * (d * d)) = 4 * (2 * K + 1)) ∧ ∃ w, v = 4 * w) ∨
      ((∃ K, u * u + (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * (d * d * (d * d)) = 8 * (2 * K + 1)) ∧ ∃ w, v = 8 * w) := by
  obtain ⟨a, ha⟩ := ipar u
  cases ha with
  | inr hu =>
    subst hu
    exact Or.inl ⟨2 * a * a + 2 * a + 2 * (2 * c + 1) * (2 * c + 1) * (d * d * (d * d)), by lib_int⟩
  | inl hu =>
    obtain ⟨b, hb⟩ := ipar d
    cases hb with
    | inl hd => exact (hcop a b hu hd).elim
    | inr hd =>
      have hq : (2 * (2 * c + 1)) * (2 * (2 * c + 1)) * (d * d * (d * d)) =
          4 * (2 * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) + 1) *
            (2 * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) + 1) := by
        rw [hd]; lib_int
      rw [hq] at hv
      rw [hq]
      cases core (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) u v hv a hu with
      | inl h => exact Or.inr (Or.inl h)
      | inr h => exact Or.inr (Or.inr h)

end V2Even

#print axioms V2Even.two_mul_eq_zero
#print axioms V2Even.cancel2
#print axioms V2Even.even_of_sq
#print axioms V2Even.half
#print axioms V2Even.core
#print axioms V2Even.num_cases_even
