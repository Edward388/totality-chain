/-
  bsd/Rank2Cert72.lean — T39 cycle 420 (goal G135): rank ≥ 2 for 6 of the 9 congruent curves in 15001–15200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert72
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (15035, (true, 1264924, 9, 384555682), (false, 1541599, 16, 4378853199)),
   (15067, (true, 1247389, 5, 1328129088), (true, 1130901099250129, 161130, 35683283508859377509617)),
   (15105, (true, 811801, 7, 300461876), (true, 1655280, 7, 1904888700)),
   (15106, (false, 623294, 15, 2637851104), (true, 103194, 1, 32792760)),
   (15169, (true, 970225, 3, 946163420), (true, 4888760668, 371, 309079384907238)),
   (15170, (true, 1413721, 4, 1655954781), (true, 243089, 4, 6601287))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert72

#print axioms Rank2Cert72.on_curve
#print axioms Rank2Cert72.indep
#print axioms Rank2Cert72.count
