/-
  bsd/HtDbl.lean — T39 (goal G906a4-2): the height inequality for doubling on E_n, in Nat form.
  With N = u² + n²d⁴ (n ≥ 1) and x(2R) = N²/(2vd)² reduced by the common factor g² (g·g·A = N·N, A the reduced
  numerator) and g ∣ c (c = 8n⁴ by bsd/GcdDbl):
      ht_u    u⁴ ≤ c²·A          ht_d    d⁸ ≤ c²·A
  so H(R)⁴ ≤ (8n⁴)²·H(2R) for H(u/d²) = max(|u|, d²).
    le_of_dvd'   g ∣ c, 0 < c ⇒ g ≤ c (by hand)
    sq_le        a ≤ b ⇒ a·a ≤ b·b
  Lean 4 core plus lib/Semi (lib_nat).
-/
import lib.Semi

namespace HtDbl

theorem le_of_dvd' {g c : Nat} (h : g ∣ c) (hc : 0 < c) : g ≤ c := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => rw [hk] at hc; exact absurd hc (Nat.lt_irrefl 0)
  | succ k =>
    rw [hk, show g * (k + 1) = g + g * k by lib_nat]
    exact Nat.le_add_right g (g * k)

theorem sq_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

theorem key (N g A c : Nat) (hA : g * g * A = N * N) (hg : g ≤ c) : N * N ≤ c * c * A := by
  rw [← hA]; exact Nat.mul_le_mul_right A (sq_le hg)

theorem ht_u (u d n g A c : Nat) (hA : g * g * A = (u * u + n * n * (d * d * (d * d))) * (u * u + n * n * (d * d * (d * d))))
    (hg : g ≤ c) : (u * u) * (u * u) ≤ c * c * A :=
  Nat.le_trans (sq_le (Nat.le_add_right (u * u) _)) (key _ g A c hA hg)

theorem ht_d (u d n g A c : Nat) (hn : 1 ≤ n)
    (hA : g * g * A = (u * u + n * n * (d * d * (d * d))) * (u * u + n * n * (d * d * (d * d))))
    (hg : g ≤ c) : (d * d * (d * d)) * (d * d * (d * d)) ≤ c * c * A := by
  have h1 : d * d * (d * d) ≤ n * n * (d * d * (d * d)) := by
    have h := Nat.mul_le_mul_right (d * d * (d * d)) (Nat.mul_le_mul hn hn)
    rwa [show 1 * 1 * (d * d * (d * d)) = d * d * (d * d) by lib_nat] at h
  have h2 : d * d * (d * d) ≤ u * u + n * n * (d * d * (d * d)) := Nat.le_trans h1 (Nat.le_add_left _ _)
  exact Nat.le_trans (sq_le h2) (key _ g A c hA hg)

end HtDbl

#print axioms HtDbl.le_of_dvd'
#print axioms HtDbl.sq_le
#print axioms HtDbl.key
#print axioms HtDbl.ht_u
#print axioms HtDbl.ht_d
