/-
  bsd/Rank2Cert645.lean — T39 cycle 1482 (goal G835): rank ≥ 2 for 2 of the 5 congruent curves in 129601–129800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert645
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (129642, (true, 629442, 1, 488675880), (false, 115153871, 400, 222586224663383)),
   (129721, (false, 1540081, 5, 3541823928), (false, 313099993, 239, 130996460459424))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert645

#print axioms Rank2Cert645.on_curve
#print axioms Rank2Cert645.indep
#print axioms Rank2Cert645.count
