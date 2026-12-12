/-
  bsd/Rank2Cert33.lean — T39 cycle 373 (goal G94): rank ≥ 2 for 4 of the 7 congruent curves in 7201–7400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert33
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (7210, (true, 5198410, 1, 11852374800), (true, 882014, 11, 121907688)),
   (7298, (false, 98, 1, 72240), (true, 775779414835489, 179550, 20589989509434690558737)),
   (7361, (false, 1089, 1, 240240), (true, 28685817, 43, 135244065216)),
   (7395, (true, 525625, 8, 165782125), (true, 42891, 1, 8749764))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert33

#print axioms Rank2Cert33.on_curve
#print axioms Rank2Cert33.indep
#print axioms Rank2Cert33.count
