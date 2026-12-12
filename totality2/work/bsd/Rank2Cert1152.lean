/-
  bsd/Rank2Cert1152.lean — T39 cycle 2660 (goal G901): rank ≥ 2 for 1 of the 8 congruent curves in 231001–231200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1152
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (231041, (true, 8583548323848481, 35120, 794805405184519697507121), (true, 261388735285441, 31199, 2153893580471043454560))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1152

#print axioms Rank2Cert1152.on_curve
#print axioms Rank2Cert1152.indep
#print axioms Rank2Cert1152.count
