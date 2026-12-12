/-
  bsd/Rank2Cert84.lean — T39 cycle 432 (goal G147): rank ≥ 2 for 8 of the 14 congruent curves in 17401–17600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert84
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (17401, (true, 8077725035107225, 316032, 708992414482389359561405), (true, 27448179448356241, 1071403, 3118979639687407433700600)),
   (17402, (true, 19602, 1, 1263240), (true, 5056524, 5, 11328299268)),
   (17435, (true, 22275, 1, 2069100), (true, 165929949025, 1212, 66780759338155025)),
   (17458, (false, 22743, 2, 9957045), (false, 472916150, 831, 261971599190840)),
   (17459, (true, 628849, 6, 16030495), (true, 31213, 1, 4571112)),
   (17490, (true, 70225, 2, 1615175), (true, 18150, 1, 653400)),
   (17561, (false, 13689, 1, 1287000), (true, 100793, 1, 31510248)),
   (17570, (true, 6509405, 19, 3733722825), (false, 148526, 3, 20914768))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert84

#print axioms Rank2Cert84.on_curve
#print axioms Rank2Cert84.indep
#print axioms Rank2Cert84.count
