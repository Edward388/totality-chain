/-
  bsd/Rank2Cert211.lean — T39 cycle 573 (goal G287): rank ≥ 2 for 3 of the 9 congruent curves in 42801–43000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert211
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (42833, (false, 2894143, 148, 1596099092385), (true, 25301674225, 597, 3209496276105260)),
   (42882, (false, 419006, 15, 6239614528), (false, 9961098, 31, 126205679880)),
   (42889, (true, 2379223, 3, 3621267188), (true, 126440589121, 142, 44959306887389895))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert211

#print axioms Rank2Cert211.on_curve
#print axioms Rank2Cert211.indep
#print axioms Rank2Cert211.count
