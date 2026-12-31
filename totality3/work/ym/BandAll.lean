/-
  ym/BandAll — T45, CL1-b3 (Band0, region of BandP, step 47m-15ft): **the bound of the loss for all boxes in the region of BandP**.
    all      ∃ C s, BandP C s 11522 0: every k with (2^k)^11522 ≤ 1 + β, not only k ≥ 3
    single   for every box k there is a coupling from which on the loss is at most C (1 + β)^s, with the same C and s for all boxes
  Large boxes at a fixed coupling are not covered: Band0, OneCell and T45 stay open.  Lean 4 core only, no axioms.
-/
import ym.BandFin

namespace BandAll

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open SU2Char (cN)
open LinkIntegral (pwR)
open BoxDbl (b2)
open BandPoly (BandP bandp_all)
open LossFall (Ls)

/-- **all boxes** -/
theorem all : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ BandP C s 11522 0 := by
  obtain ⟨C, s, C0, h⟩ := BandFin.fin
  obtain ⟨C', C0', h'⟩ := bandp_all C C0 s 11522 3 h
  exact ⟨C', 28 + s, C0', h'⟩

/-- **one constant for all boxes, from some coupling on** -/
theorem single : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ ∀ k : Nat, ∃ G : Q, ∀ g : Q, ratO.le ratR.zero g → ratO.le G (b2 g) → Ls g k (ratR.mul C (pwR ratR (BandPoly.y g) s)) := by
  obtain ⟨C, s, C0, h⟩ := all
  refine ⟨C, s, C0, fun k => ⟨pwR ratR (cN ratR (2 ^ k)) 11522, fun g hg hG => h g hg k (Nat.zero_le k) (ratO.le_trans _ _ _ hG ?_)⟩⟩
  refine UVRec.of_cert ratR ratO _ _ _ RatPow.o1 ?_
  unfold BandPoly.y
  generalize b2 g = x
  lib_ring

end BandAll
#print axioms BandAll.all
#print axioms BandAll.single
