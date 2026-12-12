/-
  bsd/Rank2Cert313.lean — T39 cycle 691 (goal G404): rank ≥ 2 for 2 of the 6 congruent curves in 63201–63400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert313
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (63273, (true, 3552327, 7, 3268140840), (false, 10551296, 165, 5595399131392)),
   (63330, (true, 202005, 1, 86213925), (true, 10836030, 7, 34176225600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert313

#print axioms Rank2Cert313.on_curve
#print axioms Rank2Cert313.indep
#print axioms Rank2Cert313.count
