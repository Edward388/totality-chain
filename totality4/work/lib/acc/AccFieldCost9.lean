/-
  lib/acc/AccFieldCost9.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F9: the
  explicit cost of the whole finite-field build ffD k f (tower plus Frobenius filter). With S the size of the tower
  degD (baseD k) f f, E its exponent and p = k + 1,
      ffCost k hp f ≤ f·(Xb S E f + 1) + S·(p^f + 1)                                          (ffCost_top)
  replacing ffCost_le (AccFieldCost5), whose uniform step hypothesis no finite bound meets.
    ffCost_top
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost8

namespace LibAccFieldCost9
open LibKumTower LibAccFieldTowerD LibAccFieldCost4 LibAccFieldCost5 LibAccFieldCost7 LibAccFieldCost8

/-- **The explicit field-build cost.** -/
theorem ffCost_top (k : Nat) (hp : LibZp.Prime1 k) (f : Nat) :
    ffCost k hp f ≤ f * (Xb (sz (degD (baseD k hp).2 f f).2) (degD (baseD k hp).2 f f).2.e f + 1) +
      sz (degD (baseD k hp).2 f f).2 * (((degD (baseD k hp).2 f f).2.p1 + 1) ^ f + 1) := by
  unfold ffCost
  rw [fixCnt_eq]
  have hl : (degD (baseD k hp).2 f f).2.els.length = sz (degD (baseD k hp).2 f f).2 := (len_units _).symm
  rw [hl]
  exact Nat.add_le_add_right (degCost_top (baseD k hp).2 f f) _

end LibAccFieldCost9

#print axioms LibAccFieldCost9.ffCost_top
