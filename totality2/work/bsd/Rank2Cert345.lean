/-
  bsd/Rank2Cert345.lean — T39 cycle 778 (goal G489): rank ≥ 2 for 4 of the 14 congruent curves in 69601–69800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert345
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (69665, (true, 15477290001771049, 457745, 640135785848205574236468), (true, 61970666901025, 28448, 202508679246476861775)),
   (69674, (true, 3661218, 7, 2530467192), (true, 6658124, 1, 17179243620)),
   (69745, (true, 3553225, 7, 1833464100), (false, 646416, 17, 16197333348)),
   (69771, (true, 9601563, 11, 14171906988), (true, 1485088730848801, 73984, 55305954737604400567985))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert345

#print axioms Rank2Cert345.on_curve
#print axioms Rank2Cert345.indep
#print axioms Rank2Cert345.count
