/-
  bsd/Rank2Cert882.lean — T39 cycle 2110 (goal G874): rank ≥ 2 for 2 of the 7 congruent curves in 177001–177200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert882
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (177123, (true, 728433, 2, 144472545), (true, 7288125, 1, 19669595400)),
   (177177, (true, 252252, 1, 90180090), (false, 414164751, 50, 3196189803807))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert882

#print axioms Rank2Cert882.on_curve
#print axioms Rank2Cert882.indep
#print axioms Rank2Cert882.count
