/-
  bsd/Rank2Cert463.lean — T39 cycle 1082 (goal G714): rank ≥ 2 for 3 of the 7 congruent curves in 93201–93400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert463
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (93203, (true, 3191328572041, 5790, 1160197304105029661), (true, 304861942141872025, 323268, 168241472008323022260688445)),
   (93219, (true, 80791537, 4, 726063803081), (true, 53419054731, 715, 5578283872916496)),
   (93314, (false, 2221106, 5, 1063141728), (true, 39106024617361, 15630, 198700254223707903641))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert463

#print axioms Rank2Cert463.on_curve
#print axioms Rank2Cert463.indep
#print axioms Rank2Cert463.count
