/-
  lib/FpData.lean — T46 shared library (G1590): the prime field 𝔽_p (p = k m + 1 = 2m + 3, LibMod.znR) as LibKumTower.FFData —
  the base of the Kummer towers: complete list allZN, Fermat on the units (LibFermat.fermat_unit), characteristic p, |U| = p − 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumTower
import lib.FFInst
import lib.Jacobsthal

namespace LibFpData
open DetChain LibRing LibMod LibEulerCrit LibZp LibKumUnits LibKumTower LibLegSum LibFFInst

variable (m : Nat) (hp : Prime1 (k m))

theorem one_ne : (znR (k m)).one ≠ (znR (k m)).zero := fun h => by
  have e := congrArg Subtype.val h
  have e1 : md (k m + 1) 1 = md (k m + 1) 0 := e
  rw [md_of_lt (pos (k m)) (show 1 < k m + 1 from Nat.succ_lt_succ (Nat.zero_lt_succ _)), md_of_lt (pos (k m)) (pos (k m))] at e1
  exact Nat.noConfusion e1

theorem len_U : (erase (decZN (k m)) (znR (k m)).zero (allZN m)).length = k m := by
  have h := len_erase (decZN (k m)) (znR (k m)).zero (mem_allZN m _) (dist_allZN m)
  rw [len_eq, len_eq, LibJac.len_allZN m] at h
  exact Nat.succ.inj h

include hp in
/-- **𝔽_p as finite-field data.** -/
def fpData : FFData (ZN (k m)) where
  K := znR (k m)
  dec := decZN (k m)
  els := allZN m
  comp := mem_allZN m
  dist := dist_allZN m
  nozd := zp_noZD (k m) hp
  one_ne := one_ne m
  fer := fun x hx => by
    rw [len_U m]
    exact LibFermat.fermat_unit (k m) hp x (ne_of_mem_erase _ _ hx)
  p1 := k m
  hp := hp
  hch := LibFFInst.castN_p_zero m
  e := 1
  hQ := by rw [len_U m]; show k m + 1 = 1 * (k m + 1); lib_nat

theorem fpData_U : (erase (fpData m hp).dec (fpData m hp).K.zero (fpData m hp).els).length = k m := len_U m

end LibFpData

#print axioms LibFpData.one_ne
#print axioms LibFpData.len_U
#print axioms LibFpData.fpData

#print axioms LibFpData.fpData_U
