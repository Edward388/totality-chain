/-
  bsd/Rank2Cert679.lean — T39 cycle 1550 (goal G840): rank ≥ 2 for 3 of the 11 congruent curves in 136401–136600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert679
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (136401, (false, 14592, 73, 87805290672), (true, 73121027281, 255, 19626584469742304)),
   (136554, (true, 247500, 1, 102692700), (true, 96152034, 25, 434253813048)),
   (136561, (true, 69692304049, 495, 16138995996792968), (true, 209306617609489, 37905, 1054352601053253103888))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert679

#print axioms Rank2Cert679.on_curve
#print axioms Rank2Cert679.indep
#print axioms Rank2Cert679.count
