/-
  bsd/Rank2Cert172.lean — T39 cycle 531 (goal G245): rank ≥ 2 for 2 of the 6 congruent curves in 35001–35200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert172
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (35122, (true, 31953897, 26, 120888397995), (true, 875691250, 137, 17058087320400)),
   (35139, (true, 36517, 1, 1898884), (true, 75416200275, 1397, 8617636546082460))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert172

#print axioms Rank2Cert172.on_curve
#print axioms Rank2Cert172.indep
#print axioms Rank2Cert172.count
