/-
  bsd/Rank2Cert874.lean — T39 cycle 2088 (goal G873): rank ≥ 2 for 2 of the 7 congruent curves in 175401–175600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert874
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (175570, (true, 158890850, 29, 739795797600), (true, 470304306, 47, 5769213557904)),
   (175595, (true, 63014845180, 279, 15441855104025350), (true, 210991573751401, 31694, 1681774841103335033901))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert874

#print axioms Rank2Cert874.on_curve
#print axioms Rank2Cert874.indep
#print axioms Rank2Cert874.count
