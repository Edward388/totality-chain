/-
  lib/acc/AccRelNeut.lean — T46 shared library, P vs NP cell 5' (round 1488, relatively neutral units, first step).
  A standard MOD_6 gate (AccXm6W.gW, value gval of its weighted count) outputs 1 exactly when its count is not 0
  mod 6; its output depends only on the count mod 6 (LibAccUnitW.gval_md) and is 1 whenever the count is 1..5 mod 6
  (gval_nz). Hence a unit may move a large gate's count, not only keep it mod 6, as long as every state stays
  nonzero mod 6 (gW_rel): e.g. from a base point where every large gate counts 3 mod 6, changes of total size at
  most 2 per gate keep every large gate on.
    gval_small, gval_nz, gW_rel
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCirc
import lib.acc.AccOddUnitD
namespace LibAccRelNeut
set_option autoImplicit false
open LibMod (md md_lt spec)
open LibAccXm6W (cntW gW)
open LibAccSymLCirc (gval)
open LibAccOddUnitD (six_pos)
open LibAccUnitW (gval_md)

theorem gval_small : ∀ r : Nat, r < 6 → r ≠ 0 → gval r = true
  | 0, _, h => absurd rfl h
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | r + 6, hr, _ => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 6 r))

/-- **A MOD_6 gate is on whenever its count is nonzero mod 6.** -/
theorem gval_nz (t : Nat) (h : md 6 t ≠ 0) : gval t = true :=
  (gval_md t).trans (gval_small (md 6 t) (md_lt six_pos t) h)

/-- **Relative neutrality.** Two inputs at which a gate's count is nonzero mod 6 give the gate the same output. -/
theorem gW_rel (ws : List Nat) (c : Nat) (x y : List Bool) (hx : md 6 (cntW ws x + c) ≠ 0)
    (hy : md 6 (cntW ws y + c) ≠ 0) : gW ws c x = gW ws c y :=
  (gval_nz _ hx).trans (gval_nz _ hy).symm

end LibAccRelNeut
#print axioms LibAccRelNeut.gval_small
#print axioms LibAccRelNeut.gval_nz
#print axioms LibAccRelNeut.gW_rel
