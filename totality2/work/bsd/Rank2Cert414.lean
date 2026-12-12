/-
  bsd/Rank2Cert414.lean — T39 cycle 976 (goal G641): rank ≥ 2 for 6 of the 10 congruent curves in 83401–83600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert414
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (83410, (true, 1187500, 3, 1002677500), (true, 34338570781, 537, 4541327789811479)),
   (83419, (false, 72214079, 180, 22959681333281), (true, 3713517848401, 3770, 6781598938456727601)),
   (83426, (false, 647150, 3, 306273520), (true, 1670998, 1, 2157356712)),
   (83505, (true, 85849, 1, 5837732), (false, 519737495, 631, 757896942878900)),
   (83569, (false, 14400, 1, 9878280), (true, 10992095559744445969, 4555793, 35986988061637752785778074640)),
   (83585, (false, 4624, 1, 5675076), (true, 485412244089855625, 834813, 335750154885361941837596000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert414

#print axioms Rank2Cert414.on_curve
#print axioms Rank2Cert414.indep
#print axioms Rank2Cert414.count
