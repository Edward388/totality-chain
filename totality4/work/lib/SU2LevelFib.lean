/-
  lib/SU2LevelFib.lean — T46 shared library: the genus g counts of SU(2) at levels 3 and 4 for every g
  (lib/SU2LevelHandle, lib/SU2LevelEven).
    lk            fib: Fibonacci numbers (lib/FibCont);  lk n = fib n + fib (n + 2) is the Lucas number L_(n+1)
    level3        Hpe 1 (2m) 0 0 and Hpe 1 (2m) 2 0 in terms of 5^m and Fibonacci numbers
    even_odd_g    Ze 1 (2m + 2) = 5^(m+1) F_(2m+1),  Ze 1 (2m + 3) = 5^(m+1) L_(2m+2)
    three_odd, three_even    Zg 3 (2m + 2) = 2^(2m+2) 5^(m+1) F_(2m+1),  Zg 3 (2m + 3) = 2^(2m+3) 5^(m+1) L_(2m+2)
    four_val      6 Zg 4 g = 12^g + 3 * 4^g + 2 * 3^g
    fib_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelEven
import lib.NatBig
import lib.FibCont

namespace LibSU2LevelFib
open LibSU2LevelHandle LibSU2LevelEven
open LibFibCont (fib)

/-- Lucas number with index n + 1. -/
def lk (n : Nat) : Nat := fib n + fib (n + 2)

/-- **Two handles at level 3 with labels 0 and 2.** -/
theorem two_h (g : Nat) : Hpe 1 (g + 2) 0 0 = 5 * Hpe 1 g 0 0 + 5 * Hpe 1 g 2 0 ∧
    Hpe 1 (g + 2) 2 0 = 5 * Hpe 1 g 0 0 + 10 * Hpe 1 g 2 0 := by
  rw [(fib_step (g + 1)).1, (fib_step (g + 1)).2, (fib_step g).1, (fib_step g).2]
  generalize Hpe 1 g 0 0 = x; generalize Hpe 1 g 2 0 = y
  exact ⟨by lib_natb, by lib_natb⟩

/-- **An even positive number of handles.** -/
theorem level3 : ∀ m, Hpe 1 (2 * m + 2) 0 0 = 5 ^ (m + 1) * fib (2 * m + 1) ∧ Hpe 1 (2 * m + 2) 2 0 = 5 ^ (m + 1) * fib (2 * m + 2)
  | 0 => ⟨by decide, by decide⟩
  | m + 1 => by
    have ih := level3 m
    have t := two_h (2 * m + 2)
    show Hpe 1 (2 * m + 2 + 2) 0 0 = 5 ^ (m + 1) * 5 * fib (2 * m + 1 + 2) ∧ Hpe 1 (2 * m + 2 + 2) 2 0 = 5 ^ (m + 1) * 5 * fib (2 * m + 2 + 2)
    rw [t.1, t.2, ih.1, ih.2]
    show _ = 5 ^ (m + 1) * 5 * (fib (2 * m + 2) + fib (2 * m + 1)) ∧ _ = 5 ^ (m + 1) * 5 * ((fib (2 * m + 2) + fib (2 * m + 1)) + fib (2 * m + 2))
    generalize 5 ^ (m + 1) = p; generalize fib (2 * m + 1) = a; generalize fib (2 * m + 2) = b
    exact ⟨by lib_natb, by lib_natb⟩

theorem even_odd_g (m : Nat) : Ze 1 (2 * m + 2) = 5 ^ (m + 1) * fib (2 * m + 1) ∧ Ze 1 (2 * m + 3) = 5 ^ (m + 1) * lk (2 * m + 1) := by
  refine ⟨(level3 m).1, ?_⟩
  show Hpe 1 (2 * m + 2 + 1) 0 0 = _
  rw [(fib_step (2 * m + 2)).1, (level3 m).1, (level3 m).2]
  show _ = 5 ^ (m + 1) * (fib (2 * m + 1) + (fib (2 * m + 2) + fib (2 * m + 1)))
  generalize 5 ^ (m + 1) = p; generalize fib (2 * m + 1) = a; generalize fib (2 * m + 2) = b; lib_natb

/-- **Level 3, even genus: Fibonacci numbers.** -/
theorem three_even (m : Nat) : Zg 3 (2 * m + 2) = 2 ^ (2 * m + 2) * (5 ^ (m + 1) * fib (2 * m + 1)) := by
  rw [← (even_odd_g m).1]; exact Zg_even 1 (2 * m + 2)

/-- **Level 3, odd genus: Lucas numbers.** -/
theorem three_odd (m : Nat) : Zg 3 (2 * m + 3) = 2 ^ (2 * m + 3) * (5 ^ (m + 1) * lk (2 * m + 1)) := by
  rw [← (even_odd_g m).2]; exact Zg_even 1 (2 * m + 3)

/-- **One handle at level 4.** -/
theorem four_step (g : Nat) : Hp 4 (g + 1) 0 0 = 5 * Hp 4 g 0 0 + 3 * Hp 4 g 2 0 + Hp 4 g 4 0 ∧
    Hp 4 (g + 1) 2 0 = 3 * Hp 4 g 0 0 + 9 * Hp 4 g 2 0 + 3 * Hp 4 g 4 0 ∧
    Hp 4 (g + 1) 4 0 = Hp 4 g 0 0 + 3 * Hp 4 g 2 0 + 5 * Hp 4 g 4 0 := by
  have e : ∀ i, Hp 4 (g + 1) i 0 = 0 + Hd 4 i 0 * Hp 4 g 0 0 + Hd 4 i 1 * Hp 4 g 1 0 + Hd 4 i 2 * Hp 4 g 2 0
      + Hd 4 i 3 * Hp 4 g 3 0 + Hd 4 i 4 * Hp 4 g 4 0 := fun _ => rfl
  rw [e 0, e 2, e 4]
  rw [show Hd 4 0 0 = 5 by decide, show Hd 4 0 1 = 0 by decide, show Hd 4 0 2 = 3 by decide, show Hd 4 0 3 = 0 by decide,
    show Hd 4 0 4 = 1 by decide, show Hd 4 2 0 = 3 by decide, show Hd 4 2 1 = 0 by decide, show Hd 4 2 2 = 9 by decide,
    show Hd 4 2 3 = 0 by decide, show Hd 4 2 4 = 3 by decide, show Hd 4 4 0 = 1 by decide, show Hd 4 4 1 = 0 by decide,
    show Hd 4 4 2 = 3 by decide, show Hd 4 4 3 = 0 by decide, show Hd 4 4 4 = 5 by decide]
  generalize Hp 4 g 0 0 = a; generalize Hp 4 g 1 0 = b; generalize Hp 4 g 2 0 = c; generalize Hp 4 g 3 0 = d
  generalize Hp 4 g 4 0 = f
  exact ⟨by lib_natb, by lib_natb, by lib_natb⟩

theorem four_col : ∀ g, 6 * Hp 4 g 0 0 = 12 ^ g + 3 * 4 ^ g + 2 * 3 ^ g ∧ 6 * Hp 4 g 2 0 + 2 * 3 ^ g = 2 * 12 ^ g ∧
    6 * Hp 4 g 4 0 + 3 * 4 ^ g = 12 ^ g + 2 * 3 ^ g
  | 0 => ⟨by decide, by decide, by decide⟩
  | g + 1 => by
    have ih := four_col g
    rw [(four_step g).1, (four_step g).2.1, (four_step g).2.2]
    show _ = 12 ^ g * 12 + 3 * (4 ^ g * 4) + 2 * (3 ^ g * 3) ∧ _ + 2 * (3 ^ g * 3) = 2 * (12 ^ g * 12) ∧
      _ + 3 * (4 ^ g * 4) = 12 ^ g * 12 + 2 * (3 ^ g * 3)
    have i1 := ih.1; have i2 := ih.2.1; have i3 := ih.2.2
    generalize Hp 4 g 0 0 = a at i1 ⊢; generalize Hp 4 g 2 0 = c at i2 ⊢; generalize Hp 4 g 4 0 = f at i3 ⊢
    generalize 12 ^ g = u at i1 i2 i3 ⊢; generalize 4 ^ g = v at i1 i3 ⊢; generalize 3 ^ g = w at i1 i2 i3 ⊢
    refine ⟨LibSU2LevelRefl.add_cancel_l (6 * w + 3 * v) _ _ ?_, LibSU2LevelRefl.add_cancel_l (12 * w + 9 * v) _ _ ?_,
      LibSU2LevelRefl.add_cancel_l (6 * w + 3 * v) _ _ ?_⟩
    · rw [show 6 * w + 3 * v + 6 * (5 * a + 3 * c + f) = 5 * (6 * a) + 3 * (6 * c + 2 * w) + (6 * f + 3 * v) by lib_natb, i1, i2, i3]; lib_natb
    · rw [show 12 * w + 9 * v + (6 * (3 * a + 9 * c + 3 * f) + 2 * (w * 3)) = 3 * (6 * a) + 9 * (6 * c + 2 * w) + 3 * (6 * f + 3 * v) by lib_natb, i1, i2, i3]; lib_natb
    · rw [show 6 * w + 3 * v + (6 * (a + 3 * c + 5 * f) + 3 * (v * 4)) = 6 * a + 3 * (6 * c + 2 * w) + 5 * (6 * f + 3 * v) by lib_natb, i1, i2, i3]; lib_natb

/-- **Level 4: 6 Z_g = 12^g + 3 4^g + 2 3^g.** -/
theorem four_val (g : Nat) : 6 * Zg 4 g = 12 ^ g + 3 * 4 ^ g + 2 * 3 ^ g := (four_col g).1

/-- **Spot checks.** -/
theorem fib_check : Zg 3 2 = 20 ∧ Zg 3 3 = 120 ∧ Ze 1 5 = 175 ∧ lk 3 = 7 ∧ Zg 4 2 = 35 := by decide

end LibSU2LevelFib

#print axioms LibSU2LevelFib.two_h
#print axioms LibSU2LevelFib.level3
#print axioms LibSU2LevelFib.even_odd_g
#print axioms LibSU2LevelFib.three_even
#print axioms LibSU2LevelFib.three_odd
#print axioms LibSU2LevelFib.four_step
#print axioms LibSU2LevelFib.four_col
#print axioms LibSU2LevelFib.four_val
#print axioms LibSU2LevelFib.fib_check
