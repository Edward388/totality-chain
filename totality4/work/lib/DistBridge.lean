/-
  lib/DistBridge.lean — T46 shared library, cycle 147: fast distinctness test → LibPoly.Dist (for the pigeonhole lemma).

    cnt_eq              LibISort.cnt x l = LibDist.cnt x l   (the two count definitions agree)
    dist_of_distinctM   LibMSort.distinctM l = true ⇒ LibPoly.Dist l
    dist_of_distinctB   LibDistB.distinctB l = true ⇒ LibPoly.Dist l
  So the distinctness of a computed list can be fed directly into LibDist.sub_len, pigeon.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MergeSort
import lib.Distinct

namespace LibDistBridge
open LibBoolNat

theorem cnt_eq (x : Nat) : ∀ l : List Nat, LibISort.cnt x l = LibDist.cnt x l
  | [] => rfl
  | a :: l => by
    show cond (Nat.beq x a) 1 0 + LibISort.cnt x l
      = LibSemi.natS.add (LibLegSum.indK LibSemi.natS (decide (a = x))) (LibSum.sum LibSemi.natS (fun y => LibLegSum.indK LibSemi.natS (decide (y = x))) l)
    rw [cnt_eq x l]
    cases h : Nat.beq x a
    · have hne : a ≠ x := fun e => beq_ne h e.symm
      rw [decide_eq_false hne]; rfl
    · have he : a = x := (beq_eq h).symm
      rw [decide_eq_true he]; rfl

theorem dist_of_distinctM {l : List Nat} (h : LibMSort.distinctM l = true) : LibPoly.Dist l :=
  LibDist.atmost_dist l (fun z => by rw [← cnt_eq]; exact LibMSort.distinctM_sound h z)

theorem dist_of_distinctB {l : List Nat} (h : LibDistB.distinctB l = true) : LibPoly.Dist l :=
  LibDist.atmost_dist l (fun z => by rw [← cnt_eq]; exact LibDistB.distinctB_sound h z)

end LibDistBridge

#print axioms LibDistBridge.cnt_eq
#print axioms LibDistBridge.dist_of_distinctM

#print axioms LibDistBridge.dist_of_distinctB
