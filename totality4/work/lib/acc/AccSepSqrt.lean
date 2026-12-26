/-
  lib/acc/AccSepSqrt.lean — T46 shared library, P vs NP cell 5' (round 1022).
  **Square-root bound for depth-2 MOD_6 separation** (sep_sqrt). Gates of fan-in <= 1 (any functions) plus B MOD_6
  gates of any weights and output functions: if the mod-6 count of gates that are on separates the origin from all
  nonzero inputs on n bits, then n < 2 (2B + 9) (B + 1), so at least about sqrt(n)/2 gates read two or more inputs.
  This is AccTB6D.tb6D with s = 1. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB6D
namespace LibAccSepSqrt
set_option autoImplicit false
open LibMod (md)

open LibAccInterp (cntS)
open LibAccTB6 (cnt)
open LibAccTB6M (wsum)

/-- **Square-root bound for depth-2 MOD_6 separation.** Gates of fan-in <= 1 (any functions) and B further MOD_6
    gates (any weights and output functions): if the mod-6 count of gates that are on separates the origin from all
    nonzero inputs on n bits, then n < 2 (2B + 9) (B + 1); so at least about sqrt(n)/2 gates read two or more
    inputs. (AccTB6D.tb6D with s = 1.) -/
theorem sep_sqrt (r n B : Nat) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ 1)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    n < 2 * (2 * B + 9) * (B + 1) := by
  have := LibAccTB6D.tb6D r n 1 B (Nat.le_refl 1) g S hg hfan h w hSep
  have e : (1 + 1) * ((2 ^ (1 + 1) + B) * (1 + 1) + 1) * (B + 1) = 2 * (2 * B + 9) * (B + 1) := by
    show 2 * ((4 + B) * 2 + 1) * (B + 1) = 2 * (2 * B + 9) * (B + 1)
    generalize B = b; lib_nat
  rw [e] at this; exact this

end LibAccSepSqrt

#print axioms LibAccSepSqrt.sep_sqrt
