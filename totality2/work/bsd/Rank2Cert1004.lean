/-
  bsd/Rank2Cert1004.lean — T39 cycle 2364 (goal G886): rank ≥ 2 for 2 of the 4 congruent curves in 201401–201600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1004
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (201498, (false, 1829883, 61, 1014240100995), (true, 353202, 1, 172400760)),
   (201585, (true, 235225, 1, 58791700), (false, 7588496, 7, 17418690892))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1004

#print axioms Rank2Cert1004.on_curve
#print axioms Rank2Cert1004.indep
#print axioms Rank2Cert1004.count
