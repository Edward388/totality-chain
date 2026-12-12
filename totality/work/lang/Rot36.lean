/-
  lang/Rot36 — T47, cycle 591: the rotation by a cube root of unity on pairs of even norm:
    Rt (x, y) (x', y')  :⇔  2x' = −x − 3y ∧ 2y' = x − y,
  for x² + 3y² = 2m: x ≡ y (mod 2), the image exists, is unique, keeps the norm and x ≡ 1 (mod 3); the preimage exists and is unique;
  and x + x' + x'' = 0 along an orbit.

    Rt, par_even, rt_norm, rt_mod3, rt_img, rt_pre, rt_uniq, rt_pre_uniq, orbit_sum
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Even36

namespace Theta36

open GaussInt LibGcd Hecke32

def Rt (z w : Int × Int) : Prop := 2 * w.1 = -z.1 - 3 * z.2 ∧ 2 * w.2 = z.1 - z.2

instance (z w : Int × Int) : Decidable (Rt z w) := by unfold Rt; exact inferInstance

theorem par_even (m : Nat) (x y : Int) (h : x * x + 3 * (y * y) = Int.ofNat (2 * m)) : ∃ e, x + y = 2 * e := by
  cases int_even_odd (x + y) with
  | inl h' => exact h'
  | inr h' =>
    obtain ⟨e, he⟩ := h'
    exfalso
    have hx : x = 2 * e + 1 - y := by calc x = (x + y) - y := by lib_int
      _ = _ := by rw [he]
    rw [hx] at h
    exact int_odd_ne_even (2 * e * e + 2 * e - 2 * e * y - y + 2 * y * y) (Int.ofNat m) (by
      calc _ = (2 * e + 1 - y) * (2 * e + 1 - y) + 3 * (y * y) := by lib_int
        _ = Int.ofNat (2 * m) := h
        _ = 2 * Int.ofNat m := rfl)

theorem rt_norm (x y x' y' : Int) (h1 : 2 * x' = -x - 3 * y) (h2 : 2 * y' = x - y) :
    x' * x' + 3 * (y' * y') = x * x + 3 * (y * y) :=
  cancel4 _ _ (by calc 4 * (x' * x' + 3 * (y' * y')) = (2 * x') * (2 * x') + 3 * ((2 * y') * (2 * y')) := by lib_int
    _ = (-x - 3 * y) * (-x - 3 * y) + 3 * ((x - y) * (x - y)) := by rw [h1, h2]
    _ = _ := by lib_int)

theorem three_half (k : Int) (c : Int) (h : 2 * k = 3 * c) : ∃ d, k = 3 * d := by
  cases int_even_odd c with
  | inl hc => obtain ⟨d, hd⟩ := hc; exact ⟨d, two_cancel _ _ (by rw [h, hd]; lib_int)⟩
  | inr hc =>
    obtain ⟨d, hd⟩ := hc
    exfalso
    exact int_odd_ne_even (3 * d + 1) k (by rw [h, hd]; lib_int) |>.elim

theorem rt_mod3 (x y x' : Int) (h1 : 2 * x' = -x - 3 * y) (hx : IDv 3 (x - 1)) : IDv 3 (x' - 1) := by
  obtain ⟨c, hc⟩ := hx
  exact three_half (x' - 1) (-c - y - 1) (by calc 2 * (x' - 1) = 2 * x' - 2 := by lib_int
    _ = (-x - 3 * y) - 2 := by rw [h1]
    _ = -(x - 1) - 3 * y - 3 := by lib_int
    _ = _ := by rw [hc]; lib_int)

theorem rt_mod3_back (x y x' : Int) (h1 : 2 * x' = -x - 3 * y) (hx : IDv 3 (x' - 1)) : IDv 3 (x - 1) := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨-2 * c - y - 1, by calc x - 1 = -(2 * x') - 3 * y - 1 := by rw [h1]; lib_int
    _ = -2 * (x' - 1) - 3 * y - 3 := by lib_int
    _ = _ := by rw [hc]; lib_int⟩

theorem rt_P (n : Nat) (z w : Int × Int) (hr : Rt z w) : P3 n z ↔ P3 n w :=
  ⟨fun ⟨h1, h2⟩ => ⟨(rt_norm z.1 z.2 w.1 w.2 hr.1 hr.2).trans h1, rt_mod3 z.1 z.2 w.1 hr.1 h2⟩,
   fun ⟨h1, h2⟩ => ⟨(rt_norm z.1 z.2 w.1 w.2 hr.1 hr.2).symm.trans h1, rt_mod3_back z.1 z.2 w.1 hr.1 h2⟩⟩

theorem rt_img (m : Nat) (x y : Int) (h : x * x + 3 * (y * y) = Int.ofNat (2 * m)) : ∃ w : Int × Int, Rt (x, y) w := by
  obtain ⟨e, he⟩ := par_even m x y h
  exact ⟨(-e - y, e - y), by show 2 * (-e - y) = -x - 3 * y; rw [show 2 * (-e - y) = -(2 * e) - 2 * y by lib_int, ← he]; lib_int,
    by show 2 * (e - y) = x - y; rw [show 2 * (e - y) = 2 * e - 2 * y by lib_int, ← he]; lib_int⟩

theorem rt_pre (m : Nat) (x' y' : Int) (h : x' * x' + 3 * (y' * y') = Int.ofNat (2 * m)) : ∃ z : Int × Int, Rt z (x', y') := by
  obtain ⟨e, he⟩ := par_even m x' y' h
  exact ⟨(2 * y' - e, -e), by
    constructor
    · show 2 * x' = -(2 * y' - e) - 3 * -e
      calc 2 * x' = 2 * (x' + y') - 2 * y' := by lib_int
        _ = 2 * (2 * e) - 2 * y' := by rw [he]
        _ = _ := by lib_int
    · show 2 * y' = (2 * y' - e) - -e
      lib_int⟩

theorem rt_uniq (z w w' : Int × Int) (h : Rt z w) (h' : Rt z w') : w = w' :=
  Prod.ext (two_cancel _ _ (h.1.trans h'.1.symm)) (two_cancel _ _ (h.2.trans h'.2.symm))

theorem rt_pre_uniq (z z' w : Int × Int) (h : Rt z w) (h' : Rt z' w) : z = z' := by
  have e1 : -z.1 - 3 * z.2 = -z'.1 - 3 * z'.2 := h.1.symm.trans h'.1
  have e2 : z.1 - z.2 = z'.1 - z'.2 := h.2.symm.trans h'.2
  have hy : z.2 = z'.2 := cancel4 _ _ (by calc 4 * z.2 = -(-z.1 - 3 * z.2) - (z.1 - z.2) := by lib_int
    _ = -(-z'.1 - 3 * z'.2) - (z'.1 - z'.2) := by rw [e1, e2]
    _ = _ := by lib_int)
  exact Prod.ext (by calc z.1 = (z.1 - z.2) + z.2 := by lib_int
    _ = (z'.1 - z'.2) + z'.2 := by rw [e2, hy]
    _ = _ := by lib_int) hy

theorem orbit_sum (z w v : Int × Int) (h1 : Rt z w) (h2 : Rt w v) : z.1 + w.1 + v.1 = 0 :=
  two_cancel _ _ (by
    have e : 4 * v.1 = 2 * (-w.1 - 3 * w.2) := by rw [← h2.1]; lib_int
    have e' : 2 * v.1 = -w.1 - 3 * w.2 := h2.1
    calc 2 * (z.1 + w.1 + v.1) = 2 * z.1 + 2 * w.1 + (-w.1 - 3 * w.2) := by rw [← e']; lib_int
      _ = 2 * z.1 + (2 * w.1) - w.1 - 3 * w.2 := by lib_int
      _ = 2 * z.1 + (-z.1 - 3 * z.2) - w.1 - 3 * w.2 := by rw [h1.1]
      _ = 0 := cancel4 _ _ (by
          calc 4 * (2 * z.1 + (-z.1 - 3 * z.2) - w.1 - 3 * w.2) = 4 * z.1 - 12 * z.2 - 2 * (2 * w.1) - 6 * (2 * w.2) := by lib_int
            _ = 4 * z.1 - 12 * z.2 - 2 * (-z.1 - 3 * z.2) - 6 * (z.1 - z.2) := by rw [h1.1, h1.2]
            _ = 4 * 0 := by lib_int)
      _ = 2 * 0 := by lib_int)

end Theta36

#print axioms Theta36.par_even
#print axioms Theta36.rt_norm
#print axioms Theta36.three_half
#print axioms Theta36.rt_mod3
#print axioms Theta36.rt_mod3_back
#print axioms Theta36.rt_P
#print axioms Theta36.rt_img
#print axioms Theta36.rt_pre
#print axioms Theta36.rt_uniq
#print axioms Theta36.rt_pre_uniq
#print axioms Theta36.orbit_sum
