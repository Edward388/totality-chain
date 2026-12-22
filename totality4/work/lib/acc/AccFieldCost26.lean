/-
  lib/acc/AccFieldCost26.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F26: the counted table
  list of the SAT decision. satLC chains the counted pieces of the build: the restriction orRestC (AccSatCostB23), the
  table LFC (AccSatCostB19, with the seeds seedD and the layer count LmOf of LD) and the pruning pruneC (AccSatCostB23).
      (satLC n' k M f).1 = satL n' k M (satB n' k M f) f                                        (satLC_val)
      (satLC n' k M f).2 = orRest count + LFC count + cellsP of the table                         (satLC_cnt)
  so the build cost bc of sat_save is this count plus the (separately counted) seeds, primes, field and wrapping.
    gOf, satLC, satLC_val, satLC_cnt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost25
import lib.acc.AccSatCostB23

namespace LibAccFieldCost26
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable

/-- the formula the table is built for. -/
def gOf (n' k : Nat) (f : AF) : AF := wrapA (tr n' (orRestC k f).1)

/-- the counted table list. -/
def satLC (n' k M : Nat) (f : AF) : List (List Nat) × Nat :=
  ((pruneC n' (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1).1,
   (orRestC k f).2 +
     (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 +
     (pruneC n' (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1).2)

/-- **The counted table list is the table list.** -/
theorem satLC_val (n' k M : Nat) (f : AF) : (satLC n' k M f).1 = satL n' k M (satB n' k M f) f := by
  show (pruneC n' _).1 = LibAccSatTable.prune n' (LM n' M (satB n' k M f) (orRest k f))
  rw [pruneC_val, LFC_val]
  unfold gOf
  rw [orRestC_val]
  rfl

/-- **Its count.** -/
theorem satLC_cnt (n' k M : Nat) (f : AF) : (satLC n' k M f).2 =
    2 ^ k * (szA f + (k + 2) * lvA f) + 1 +
     (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 +
     cellsP (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1 := by
  show (orRestC k f).2 + _ + (pruneC n' _).2 = _
  rw [orRestC_cnt, pruneC_cnt]

end LibAccFieldCost26

#print axioms LibAccFieldCost26.satLC_val
#print axioms LibAccFieldCost26.satLC_cnt
