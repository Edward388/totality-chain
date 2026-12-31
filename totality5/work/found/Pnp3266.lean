/-
  T330 piece 3266. found/Pnp3266 -- chain 3, step C3-7 s4 (SeedTwo-1): the field with two elements in the form ZN 1 as
  finite-field data. The seed search of chain 3 works on values below q + 1 lifted to ZN q (Pnp3121); lib/FpData only
  covers q = k m = 2(m + 1), the odd primes. z2Data is FFData (ZN 1) with elements allZ1 = [mk 1 0, mk 1 1],
  characteristic 2 (p1 = 1) and one unit (z2_usz), so the prime 2 enters the same pipeline.
    * allZ1, mem_allZ1, dist_allZ1, one_ne1, erase_Z1, z2Data, z2_usz.
  CIC dependence: none.
-/
import lib.FpData
import lib.F2Data
namespace Found.Pnp3266
set_option autoImplicit false
open DetChain LibRing LibMod LibKumUnits LibKumTower

/-- the two elements of ZN 1. -/
def allZ1 : List (ZN 1) := (LibSum.rng 2).map (mk 1)

theorem mem_allZ1 (x : ZN 1) : x ∈ allZ1 := by
  unfold allZ1
  have h := LibFFInst.mem_map_of (mk 1) (LibFFInst.mem_rng_of 2 x.val x.property)
  rw [mk_val] at h
  exact h

theorem ne10 : mk 1 1 ≠ mk 1 0 := fun h => by
  have e : md 2 1 = md 2 0 := congrArg Subtype.val h
  exact Nat.noConfusion e

theorem dist_allZ1 : LibPoly.Dist allZ1 := by
  show (forall b, b ∈ [mk 1 1] -> b ≠ mk 1 0) /\ ((forall b, b ∈ ([] : List (ZN 1)) -> b ≠ mk 1 1) /\ True)
  refine And.intro (fun b hb => ?_) (And.intro (fun b hb => nomatch hb) True.intro)
  cases hb with
  | head => exact ne10
  | tail _ h => exact nomatch h

theorem one_ne1 : (znR 1).one ≠ (znR 1).zero := fun h => by
  have e : md 2 1 = md 2 0 := congrArg Subtype.val h
  exact Nat.noConfusion e

theorem erase_Z1 : erase (LibEulerCrit.decZN 1) (znR 1).zero allZ1 = [mk 1 1] := rfl

/-- **the field with two elements as ZN 1 data.** -/
def z2Data : FFData (ZN 1) where
  K := znR 1
  dec := LibEulerCrit.decZN 1
  els := allZ1
  comp := mem_allZ1
  dist := dist_allZ1
  nozd := LibZp.zp_noZD 1 LibF2Data.prime1_one
  one_ne := one_ne1
  fer := fun x hx => by
    rw [erase_Z1] at hx
    rw [erase_Z1]
    cases hx with
    | head => rfl
    | tail _ h => exact nomatch h
  p1 := 1
  hp := LibF2Data.prime1_one
  hch := rfl
  e := 1
  hQ := by rw [erase_Z1]; rfl

theorem z2_usz : LibKumTowerList.usz z2Data + 1 = z2Data.p1 + 1 := by
  show (erase (LibEulerCrit.decZN 1) (znR 1).zero allZ1).length + 1 = 1 + 1
  rw [erase_Z1]
  rfl

end Found.Pnp3266

#print axioms Found.Pnp3266.mem_allZ1
#print axioms Found.Pnp3266.ne10
#print axioms Found.Pnp3266.dist_allZ1
#print axioms Found.Pnp3266.one_ne1
#print axioms Found.Pnp3266.erase_Z1
#print axioms Found.Pnp3266.z2_usz
#print axioms Found.Pnp3266.z2Data
