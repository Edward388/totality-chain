/-
  bsd/Rank2Cert201.lean — T39 cycle 562 (goal G276): rank ≥ 2 for 3 of the 4 congruent curves in 40801–41000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert201
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (40874, (false, 3575138, 27, 55933544744), (true, 18695468, 7, 80370743508)),
   (40890, (true, 126150, 1, 42386400), (true, 473854, 1, 324970408)),
   (40971, (true, 6640732, 1, 17112586834), (false, 585669, 5, 643085604))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert201

#print axioms Rank2Cert201.on_curve
#print axioms Rank2Cert201.indep
#print axioms Rank2Cert201.count
