/-
  lib/SortBridge.lean — T46 shared library, cycle 151: FTAChain.isort = LibISort.isort (correctness for the sorting in the three trees).

    ins_bridge          FTAChain.ins p l = LibISort.ins p l
    isort_bridge        FTAChain.isort l = LibISort.isort l
    fta_isort_sorted    the result of FTAChain.isort is sorted
    fta_isort_cnt       the count of each value is preserved
  (FTAChain is in all three trees and had only ins_le, ins_gt — cycle 150 overlap survey.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InsSort
import lib.NatSub
import FTAChain

namespace LibSortBridge
open LibBoolNat

theorem ins_bridge (p : Nat) : ∀ l, FTAChain.ins p l = LibISort.ins p l
  | [] => rfl
  | q :: m => by
    show FTAChain.ins p (q :: m) = cond (Nat.ble p q) (p :: q :: m) (q :: LibISort.ins p m)
    cases h : Nat.ble p q
    · obtain ⟨k, hk⟩ := LibNatSub.le_ex (ble_gt h)
      rw [FTAChain.ins_gt p q m k (by rw [hk]; lib_nat), ins_bridge p m]; rfl
    · obtain ⟨k, hk⟩ := LibNatSub.le_ex (ble_le h)
      rw [FTAChain.ins_le p q m k hk.symm]; rfl

theorem isort_bridge : ∀ l, FTAChain.isort l = LibISort.isort l
  | [] => rfl
  | p :: m => by
    show FTAChain.ins p (FTAChain.isort m) = LibISort.ins p (LibISort.isort m)
    rw [isort_bridge m, ins_bridge]

theorem fta_isort_sorted (l : List Nat) : LibISort.Sorted (FTAChain.isort l) := by
  rw [isort_bridge]; exact LibISort.isort_sorted l

theorem fta_isort_cnt (x : Nat) (l : List Nat) : LibISort.cnt x (FTAChain.isort l) = LibISort.cnt x l := by
  rw [isort_bridge]; exact LibISort.isort_cnt x l

end LibSortBridge

#print axioms LibSortBridge.isort_bridge
#print axioms LibSortBridge.fta_isort_sorted
#print axioms LibSortBridge.fta_isort_cnt

#print axioms LibSortBridge.ins_bridge
