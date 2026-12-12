/-
  bsd/Rank2Cert21.lean — T39 cycle 351 (goal G79): rank ≥ 2 for 4 of the 9 congruent curves in 4801–5000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert21
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (4810, (true, 34225, 2, 5236425), (true, 105625, 4, 23512125)),
   (4841, (false, 10515263, 48, 12060784351), (false, 103366583, 289, 3974143032216)),
   (4899, (false, 2783, 116, 3477603151), (true, 347829, 5, 192001608)),
   (4921, (true, 855625, 13, 186047100), (true, 9583, 1, 804972))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert21

#print axioms Rank2Cert21.on_curve
#print axioms Rank2Cert21.indep
#print axioms Rank2Cert21.count
