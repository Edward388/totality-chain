/-
  bsd/Rank2Cert257.lean — T39 cycle 625 (goal G338): rank ≥ 2 for 6 of the 9 congruent curves in 52001–52200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert257
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (52026, (false, 55223, 2, 47150299), (true, 1628901, 1, 2077879725)),
   (52049, (true, 2563201, 7, 409599840), (false, 3887, 12, 467285273)),
   (52059, (true, 231361, 2, 48496825), (true, 502768, 1, 354577132)),
   (52098, (true, 6295650, 7, 14439595680), (true, 12787954800625, 13166, 32377443636473002025)),
   (52122, (true, 95922, 1, 24939720), (false, 33301079, 30, 190657742219)),
   (52193, (false, 1895225, 27, 52315544080), (false, 11257616, 15, 11215786652))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert257

#print axioms Rank2Cert257.on_curve
#print axioms Rank2Cert257.indep
#print axioms Rank2Cert257.count
