/-
  bsd/Rank2Cert171.lean — T39 cycle 529 (goal G243): rank ≥ 2 for 5 of the 10 congruent curves in 34801–35000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert171
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (34833, (false, 1221008, 7, 1317845780), (true, 2479342849, 55, 123342378525368)),
   (34874, (true, 314608, 3, 12112408), (false, 86903, 6, 369214469)),
   (34881, (true, 19312447, 19, 64349073404), (true, 36869217, 1, 223869885624)),
   (34891, (true, 640625, 4, 251519625), (true, 6725025, 8, 16450291215)),
   (34945, (true, 8421745, 3, 24423060500), (true, 130301553145, 1449, 38870038362177100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert171

#print axioms Rank2Cert171.on_curve
#print axioms Rank2Cert171.indep
#print axioms Rank2Cert171.count
