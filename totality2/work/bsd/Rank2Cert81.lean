/-
  bsd/Rank2Cert81.lean — T39 cycle 429 (goal G144): rank ≥ 2 for 3 of the 7 congruent curves in 16801–17000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert81
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (16835, (false, 1073296, 257, 1151964035292), (true, 88985, 2, 17352075)),
   (16898, (true, 132098, 1, 47616960), (false, 7768592, 23, 12325514760)),
   (16985, (true, 152944, 3, 1922228), (true, 17824375, 27, 54131313500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert81

#print axioms Rank2Cert81.on_curve
#print axioms Rank2Cert81.indep
#print axioms Rank2Cert81.count
