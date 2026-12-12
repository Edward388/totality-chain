/-
  bsd/Rank2Cert206.lean — T39 cycle 568 (goal G282): rank ≥ 2 for 4 of the 9 congruent curves in 41801–42000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert206
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (41810, (true, 115750985, 44, 890207753925), (false, 152525840, 1059, 579083916190600)),
   (41865, (false, 1287735, 17, 13651749000), (true, 5005981134025, 1157, 11199705320154582100)),
   (41881, (true, 260743, 1, 131414472), (true, 1190896, 3, 1232790020)),
   (41979, (false, 1310763, 217, 2263151085336), (true, 240429, 1, 116080020))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert206

#print axioms Rank2Cert206.on_curve
#print axioms Rank2Cert206.indep
#print axioms Rank2Cert206.count
