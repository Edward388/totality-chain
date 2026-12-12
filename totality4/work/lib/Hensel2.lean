/-
  lib/Hensel2.lean — T46 shared library, cycle 119: 2-adic square roots — if a ≡ 1 (mod 8) then a is a square mod every 2^k.

    int_parity        ∀ c : ℤ, ∃ d, c = 2d ∨ c = 2d + 1
    lift2             x odd, 2^(j+3) ∣ x² − a ⇒ x or x + 2^(j+2) satisfies 2^(j+4) ∣ (·)² − a (staying odd)
    sq_mod_2pow       8 ∣ a − 1 ⇒ ∀ j, ∃ x odd, 2^(j+3) ∣ x² − a
  (2-adic local solvability for agent2 BSD (mod 16 test for the Genocchi family) — the part where Hensel (LibHensel) fails at p = 2.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HenselSq
import lib.ModN

namespace LibHensel2
open LibInt LibGcd LibHensel LibMod

theorem int_parity (c : Int) : ∃ d, c = 2 * d ∨ c = 2 * d + 1 := by
  cases c with
  | ofNat n =>
    have hs := spec 2 n
    have hr := md_lt (by decide : 0 < 2) n
    generalize md 2 n = r at hs hr
    generalize dv 2 n = q at hs
    cases r with
    | zero => exact ⟨Int.ofNat q, Or.inl (by rw [hs]; show Int.ofNat (2 * q + 0) = 2 * Int.ofNat q; lib_int)⟩
    | succ r =>
      cases r with
      | zero => exact ⟨Int.ofNat q, Or.inr (by rw [hs]; show Int.ofNat (2 * q + 1) = 2 * Int.ofNat q + 1; lib_int)⟩
      | succ r => exact absurd hr (by intro h; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))))
  | negSucc n =>
    -- −(n+1) = −(2q + r) − 1 ...
    have hs := spec 2 n
    have hr := md_lt (by decide : 0 < 2) n
    generalize md 2 n = r at hs hr
    generalize dv 2 n = q at hs
    rw [show Int.negSucc n = -Int.ofNat (n + 1) from rfl, hs]
    cases r with
    | zero => exact ⟨-Int.ofNat q - 1, Or.inr (by show -Int.ofNat (2 * q + 0 + 1) = 2 * (-Int.ofNat q - 1) + 1; lib_int)⟩
    | succ r =>
      cases r with
      | zero => exact ⟨-Int.ofNat q - 1, Or.inl (by show -Int.ofNat (2 * q + 1 + 1) = 2 * (-Int.ofNat q - 1); lib_int)⟩
      | succ r => exact absurd hr (by intro h; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))))

/-- **One step.** Q = 2^(j+2). -/
theorem lift2 (a : Int) (j : Nat) (x y : Int) (hx : x = 2 * y + 1) (h : IDv (pp 2 (j + 3)) (x * x - a)) :
    ∃ x' y', x' = 2 * y' + 1 ∧ IDv (pp 2 (j + 4)) (x' * x' - a) := by
  obtain ⟨c, hc⟩ := h
  have hQ3 : pp 2 (j + 3) = pp 2 (j + 2) * 2 := rfl
  have hQ4 : pp 2 (j + 4) = pp 2 (j + 2) * 2 * 2 := rfl
  have hQ2 : pp 2 (j + 2) = pp 2 j * 2 * 2 := rfl
  rw [hQ3] at hc
  rw [hQ4]
  generalize hQ : pp 2 (j + 2) = Q at hc hQ2 ⊢
  obtain ⟨d, hd | hd⟩ := int_parity c
  · -- c = 2d: keep x
    exact ⟨x, y, hx, ⟨d, by rw [hc, hd]; lib_int⟩⟩
  · -- c = 2d + 1: x + Q, Q = 4R
    generalize pp 2 j = R at hQ2
    subst hQ2
    have hxx : x * x = a + R * 2 * 2 * 2 * c := by
      calc x * x = (x * x - a) + a := by lib_int
        _ = R * 2 * 2 * 2 * c + a := by rw [hc]
        _ = a + R * 2 * 2 * 2 * c := by lib_int
    refine ⟨x + R * 2 * 2, y + 2 * R, by rw [hx]; lib_int, ⟨d + y + 1 + R, ?_⟩⟩
    calc (x + R * 2 * 2) * (x + R * 2 * 2) - a = (x * x) - a + 2 * (R * 2 * 2) * x + (R * 2 * 2) * (R * 2 * 2) := by lib_int
      _ = (a + R * 2 * 2 * 2 * c) - a + 2 * (R * 2 * 2) * (2 * y + 1) + (R * 2 * 2) * (R * 2 * 2) := by rw [hxx, hx]
      _ = (a + R * 2 * 2 * 2 * (2 * d + 1)) - a + 2 * (R * 2 * 2) * (2 * y + 1) + (R * 2 * 2) * (R * 2 * 2) := by rw [hd]
      _ = R * 2 * 2 * 2 * 2 * (d + y + 1 + R) := by lib_int

/-- **2-adic square root.** -/
theorem sq_mod_2pow (a : Int) (h8 : IDv 8 (a - 1)) : ∀ j, ∃ x y, x = 2 * y + 1 ∧ IDv (pp 2 (j + 3)) (x * x - a)
  | 0 => by
    obtain ⟨c, hc⟩ := h8
    exact ⟨1, 0, by lib_int, ⟨-c, by
      show 1 * 1 - a = 1 * 2 * 2 * 2 * -c
      calc 1 * 1 - a = -(a - 1) := by lib_int
        _ = -(8 * c) := by rw [hc]
        _ = 1 * 2 * 2 * 2 * -c := by lib_int⟩⟩
  | j + 1 => by
    obtain ⟨x, y, hx, h⟩ := sq_mod_2pow a h8 j
    exact lift2 a j x y hx h

end LibHensel2

#print axioms LibHensel2.int_parity
#print axioms LibHensel2.lift2
#print axioms LibHensel2.sq_mod_2pow
