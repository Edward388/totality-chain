/-
  lib/acc/AccUniW.lean — T46 shared library, P vs NP cell 5' (round 890, W65 for one weight per gate). **Quadratic wires
  when every gate uses a single weight.** If each gate g reads its inputs with one common weight wt g (a g e is 0 or
  wt g, any wt g; different gates may use different weights, e.g. 1, 2, 3, 4, 5), then the gate sum is wt g times the
  support count (sw_uni), so the gate is a symmetric MOD_6 gate Fm (e6 ...) on its support (gate_uni) and the 0/1
  bound AccWires2.wires2 applies: n * n <= n + 22 * (number of wires) (uni_wires). This closes W65 on the class of
  uniform-weight circuits; the open case of W65 / W65win is gates with two or more distinct nonzero weights.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixSym
import lib.acc.AccSig3Xor
namespace LibAccUniW
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccSubPeriod (Fm)
open LibAccSig3Xor (e6 e6_lt Fm_e6)
open LibAccMod3Gates (sz)
open LibAccDep2Sep (gsum)

/-- Support of a weight row. -/
def supp (a : Nat → Nat) : Nat → Bool := fun j => !Nat.beq (a j) 0

theorem sw_uni (a : Nat → Nat) (w : Nat) (y : Nat → Bool) :
    ∀ n, (∀ e, e < n → a e = 0 ∨ a e = w) → sw a y n = w * cntS (supp a) y n
  | 0, _ => by show 0 = w * 0; rw [Nat.mul_zero]
  | n + 1, hu => by
    have ih := sw_uni a w y n (fun e he => hu e (Nat.lt_succ_of_lt he))
    show sw a y n + cond (y n) (a n) 0 = w * (cntS (supp a) y n + cond (supp a n && y n) 1 0)
    rw [ih]
    rcases hu n (Nat.lt_succ_self n) with h | h
    · have hs : supp a n = false := by show (!Nat.beq (a n) 0) = false; rw [h]; rfl
      rw [hs, h]
      cases y n
      · show _ + 0 = w * (_ + 0); rfl
      · show _ + 0 = w * (_ + 0); rfl
    · rw [h]
      cases hw : Nat.beq w 0 with
      | true =>
        have e0 : w = 0 := Nat.eq_of_beq_eq_true hw
        rw [e0]
        cases y n
        · show 0 * _ + 0 = 0 * _; lib_nat
        · show 0 * _ + 0 = 0 * _; lib_nat
      | false =>
        have hs : supp a n = true := by show (!Nat.beq (a n) 0) = true; rw [h, hw]; rfl
        rw [hs]
        cases y n
        · show _ + 0 = w * (_ + 0); rfl
        · show w * cntS (supp a) y n + w = w * (cntS (supp a) y n + 1); lib_nat

/-- **A uniform-weight MOD_6 gate is a symmetric gate on its support.** -/
theorem gate_uni (h : Nat → Bool) (a : Nat → Nat) (w n : Nat) (hu : ∀ e, e < n → a e = 0 ∨ a e = w) (y : Nat → Bool) :
    h (md 6 (sw a y n)) = Fm (e6 (fun c => h (md 6 (w * c)))) (cntS (supp a) y n) := by
  rw [Fm_e6, LibMod.md_mul_r LibAccFE1.six_pos, sw_uni a w y n hu]

/-- **uni_wires: W65 for one weight per gate.** -/
theorem uni_wires (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (wt : Nat → Nat)
    (hu : ∀ g e, e < n → a g e = 0 ∨ a g e = wt g)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) :
    n * n ≤ n + 22 * gsum (fun g => sz (supp (a g)) n) r :=
  LibAccWires2.wires2 n r (fun g => supp (a g)) (fun g => e6 (fun c => h g (md 6 (wt g * c)))) (fun g _ => e6_lt _)
    (fun y => by
      rw [← hC y]
      exact LibAccFE7.xsF_congr_lt _ _ _ _ r (fun g _ => (gate_uni (h g) (a g) (wt g) n (hu g) y).symm))

end LibAccUniW

#print axioms LibAccUniW.supp
#print axioms LibAccUniW.sw_uni
#print axioms LibAccUniW.gate_uni
#print axioms LibAccUniW.uni_wires
