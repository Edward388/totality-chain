/-
  bsd/V2Odd.lean — T39 (goal G906a3-3a, n odd): the 2-adic step of the halving descent on E_n, n odd.
  In the integer model x = u/d², y = v/d³ (u, d not both even), v² = u(u² − n²d⁴) and the doubling numerator
  N = u² + n²d⁴ satisfies
      N odd,   or   N = 2·(odd) and v even.
  Either way v₂(N) < 1 + v₂(v), so the 2-part of the reduced denominator of x(2R) = (N/(2vd))² is strictly larger
  than that of d: the 2-adic exponent of the denominator strictly decreases under halving.
    ipar          every integer is 2k or 2k + 1
    i_odd_even    2x + 1 ≠ 2y in Int
    num_cases     the dichotomy above
  Lean 4 core plus bsd/TorsionImage (Nat parity), lib/IntRing (lib_int).
-/
import bsd.TorsionImage
import lib.IntRing

namespace V2Odd

theorem ipar (c : Int) : ∃ k, c = 2 * k ∨ c = 2 * k + 1 := by
  cases c with
  | ofNat n =>
    obtain ⟨k, hk⟩ := TorsionImage.parity n
    cases hk with
    | inl h => exact ⟨Int.ofNat k, Or.inl (by rw [h]; show Int.ofNat (2 * k) = 2 * Int.ofNat k; lib_int)⟩
    | inr h => exact ⟨Int.ofNat k, Or.inr (by rw [h]; show Int.ofNat (2 * k + 1) = 2 * Int.ofNat k + 1; lib_int)⟩
  | negSucc n =>
    obtain ⟨k, hk⟩ := TorsionImage.parity n
    rw [show Int.negSucc n = -Int.ofNat (n + 1) from rfl]
    cases hk with
    | inl h => exact ⟨-Int.ofNat k - 1, Or.inr (by rw [h]; show -Int.ofNat (2 * k + 1) = 2 * (-Int.ofNat k - 1) + 1; lib_int)⟩
    | inr h => exact ⟨-Int.ofNat k - 1, Or.inl (by rw [h]; show -Int.ofNat (2 * k + 1 + 1) = 2 * (-Int.ofNat k - 1); lib_int)⟩

theorem one_ne_two_mul (z : Int) : (1 : Int) ≠ 2 * z := by
  intro h
  cases z with
  | ofNat m =>
    have e : Int.ofNat (2 * 0 + 1) = Int.ofNat (2 * m) := by
      rw [show Int.ofNat (2 * 0 + 1) = 1 from rfl, h]; show 2 * Int.ofNat m = Int.ofNat (2 * m); lib_int
    exact TorsionImage.odd_ne_even 0 m (Int.ofNat.inj e)
  | negSucc m =>
    have e : (1 : Int) = Int.negSucc (2 * m + 1) := by
      rw [h, show Int.negSucc m = -Int.ofNat (m + 1) from rfl,
        show Int.negSucc (2 * m + 1) = -Int.ofNat (2 * m + 1 + 1) from rfl]
      lib_int
    exact Int.noConfusion e

theorem i_odd_even (x y : Int) (h : 2 * x + 1 = 2 * y) : False := by
  apply one_ne_two_mul (y - x)
  have e : (1 : Int) = (2 * x + 1) - 2 * x := by lib_int
  rw [e, h]; lib_int

theorem num_cases (u d n v : Int) (hn : ∃ c, n = 2 * c + 1) (hcop : ∀ a b, u = 2 * a → d = 2 * b → False)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) :
    (∃ K, u * u + n * n * (d * d * (d * d)) = 2 * K + 1) ∨
      ((∃ K, u * u + n * n * (d * d * (d * d)) = 2 * (2 * K + 1)) ∧ ∃ w, v = 2 * w) := by
  obtain ⟨c, hc⟩ := hn
  subst hc
  obtain ⟨a, ha⟩ := ipar u
  obtain ⟨b, hb⟩ := ipar d
  cases ha with
  | inl hu =>
    cases hb with
    | inl hd => exact (hcop a b hu hd).elim
    | inr hd =>
      subst hu; subst hd
      refine Or.inl ⟨2 * a * a + 2 * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b)
        + 2 * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b), ?_⟩
      lib_int
  | inr hu =>
    cases hb with
    | inl hd =>
      subst hu; subst hd
      refine Or.inl ⟨2 * a * a + 2 * a + 8 * (2 * c + 1) * (2 * c + 1) * (b * b * (b * b)), ?_⟩
      lib_int
    | inr hd =>
      subst hu; subst hd
      refine Or.inr ⟨⟨a * a + a + (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b)
        + (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b), by lib_int⟩, ?_⟩
      obtain ⟨w, hw⟩ := ipar v
      cases hw with
      | inl h => exact ⟨w, h⟩
      | inr h =>
        subst h
        exact (i_odd_even (2 * w * w + 2 * w)
          (2 * (2 * a + 1) * (a * a + a - (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b) * (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b)
            - (4 * c * b * b + 4 * c * b + c + 2 * b * b + 2 * b)))
          (by rw [show 2 * (2 * w * w + 2 * w) + 1 = (2 * w + 1) * (2 * w + 1) by lib_int, hv]; lib_int)).elim

end V2Odd

#print axioms V2Odd.ipar
#print axioms V2Odd.one_ne_two_mul
#print axioms V2Odd.i_odd_even
#print axioms V2Odd.num_cases
