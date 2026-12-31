/-
  lib/acc/AccW65Zs.lean — T46 shared library, P vs NP cell 5' (round 871). **Open statement W65zs (not a proof).**
  zsq w t z: the inputs selected by z have weighted count 0 mod 6 under each of the weight rows w 0, ..., w (t-1).
  W65zs (open): there is C such that among the first n >= C (t + 1) inputs, any t weight rows admit a selection z of
  zero-sum inputs whose number is not divisible by 4. By AccZsBlock.zs_b2 / zs_two (and a parity-matched y for odd
  sizes) W65zs bounds the number of gates of any XOR-of-MOD_6 circuit computing the second count bit by t >= n / C - 1,
  which closes the class step W65full of route R1. Measured (round 871): for t = 1 the longest bad sequence has length 6
  (1, 1, 1, 1, 1, 3), and coordinate blocks give bad sequences of length 6 t, so C >= 6.
  Lean 4 core only, definitions only, no axioms.
-/
import lib.acc.AccZsBlock
namespace LibAccW65Zs
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)

/-- z selects inputs below n whose weighted count is 0 mod 6 in every one of the t rows. -/
def zsq (w : Nat → Nat → Nat) (t n : Nat) (z : Nat → Bool) : Prop := ∀ g, g < t → md 6 (sw (w g) z n) = 0

/-- **W65zs (open).** -/
def W65zs : Prop := ∃ C : Nat, ∀ (t n : Nat) (w : Nat → Nat → Nat), C * (t + 1) ≤ n →
  ∃ z : Nat → Bool, zsq w t n z ∧ md 4 (cntB z n) ≠ 0

end LibAccW65Zs

#print axioms LibAccW65Zs.zsq
#print axioms LibAccW65Zs.W65zs
