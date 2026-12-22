/-
  lib/acc/AccSpeedLadder.lean — T46 shared library, P vs NP cell 5' (round 12, 12a of work/PNP_MAG.md): the exponent
  ladder of alternation-trading speed-ups. One round turns a time exponent e into e' with a·e' = k·e (a = the gain of one
  alternation trade, k = the size exponent of the assumed ACC0 circuits for the fixed language, which multiplies the
  time when the circuit is guessed and evaluated).
    ladder_up    if a ≤ k, the exponent never falls: e_0 ≤ e_r for every round r (no contradiction with the hierarchy)
    ladder_down  if k < a, after r rounds a^r · e_r = k^r · e_0, so the exponent falls below any bound (contradiction)
  So the speed-up route refutes "Sig3Lang ∈ ACC0[n^k]" only for k below the trading gain a, a fixed constant: wall W3
  again, in the fixed-language form (k < a instead of every k).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccExpTransfer

namespace LibAccSpeedLadder

/-- **The exponent never falls when k ≥ a.** -/
theorem ladder_up (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e : Nat → Nat) (he : ∀ r, a * e (r + 1) = k * e r) :
    ∀ r, e 0 ≤ e r
  | 0 => Nat.le_refl _
  | r + 1 => by
    have ih := ladder_up a k ha hk e he r
    have h1 : a * e r ≤ a * e (r + 1) := by rw [he r]; exact Nat.mul_le_mul_right _ hk
    exact Nat.le_trans ih (Nat.le_of_mul_le_mul_left h1 ha)

/-- **Closed form of the ladder.** -/
theorem ladder_down (a k : Nat) (e : Nat → Nat) (he : ∀ r, a * e (r + 1) = k * e r) :
    ∀ r, a ^ r * e r = k ^ r * e 0
  | 0 => by show 1 * e 0 = 1 * e 0; rfl
  | r + 1 => by
    have ih := ladder_down a k e he r
    show a ^ r * a * e (r + 1) = k ^ r * k * e 0
    have e1 : a ^ r * a * e (r + 1) = a ^ r * (a * e (r + 1)) := by
      generalize a ^ r = p; generalize e (r + 1) = q; lib_nat
    have e2 : k ^ r * k * e 0 = k * (k ^ r * e 0) := by
      generalize k ^ r = p; generalize e 0 = q; lib_nat
    rw [e1, he r, e2, ← ih]
    generalize a ^ r = p; generalize e r = q; lib_nat

end LibAccSpeedLadder

#print axioms LibAccSpeedLadder.ladder_up
#print axioms LibAccSpeedLadder.ladder_down
