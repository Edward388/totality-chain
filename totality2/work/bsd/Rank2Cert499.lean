/-
  bsd/Rank2Cert499.lean — T39 cycle 1162 (goal G767): rank ≥ 2 for 5 of the 10 congruent curves in 100401–100600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert499
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (100457, (true, 537993, 1, 387666840), (true, 86120577, 8, 796978858815)),
   (100490, (true, 106402932090, 517, 33583999851292800), (true, 88717655190025, 9336, 831549631830633079525)),
   (100529, (true, 1352572, 3, 1169298494), (false, 817210823, 324, 300775440552301)),
   (100594, (true, 69309266, 25, 242859668064), (true, 391585181026, 1389, 212827843894262480)),
   (100595, (true, 84602224, 25, 520693452132), (true, 211310299225, 898, 89693430491272725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert499

#print axioms Rank2Cert499.on_curve
#print axioms Rank2Cert499.indep
#print axioms Rank2Cert499.count
