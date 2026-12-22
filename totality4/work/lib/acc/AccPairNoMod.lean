/-
  lib/acc/AccPairNoMod.lean — T46 shared library, P vs NP cell 5' (round 504). The block-pair bound needs the top
  to read its sum mod m: with blocks of one bit (m = 1) and three inputs, the top T(s) = [s mod 4 in {2,3}] of the
  plain sum of the one-variable ANDs x_0, x_1, x_2 computes fkM 1 x 3 (nomod_fk3), although every AND touches one
  block (sum of t_u^2 = 3 < 3*3 - 3).
    x3, cnt3, nomod_fk3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairModM
namespace LibAccPairNoMod
set_option autoImplicit false
open LibAccPairModM (fkM)

def x3 (a b c : Bool) (j : Nat) : Bool := cond (Nat.beq j 0) a (cond (Nat.beq j 1) b c)

def cnt3 (a b c : Bool) : Nat := cond a 1 0 + cond b 1 0 + cond c 1 0

/-- **A plain-sum top over one-block ANDs computes fkM 1 . 3.** -/
theorem nomod_fk3 (a b c : Bool) : fkM 1 (x3 a b c) 3 = Nat.ble 2 (cnt3 a b c % 4) := by
  cases a <;> cases b <;> cases c <;> decide

end LibAccPairNoMod

#print axioms LibAccPairNoMod.nomod_fk3
