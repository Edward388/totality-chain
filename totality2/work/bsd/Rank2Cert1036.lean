/-
  bsd/Rank2Cert1036.lean — T39 cycle 2428 (goal G889): rank ≥ 2 for 2 of the 6 congruent curves in 207801–208000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1036
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (207930, (true, 550656, 1, 378369504), (false, 527951, 4, 2386686743)),
   (207955, (true, 1990000, 1, 2791870500), (true, 2306400625, 62, 103899254745375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1036

#print axioms Rank2Cert1036.on_curve
#print axioms Rank2Cert1036.indep
#print axioms Rank2Cert1036.count
