/-
  bsd/Rank2Cert763.lean — T39 cycle 1718 (goal G848): rank ≥ 2 for 3 of the 5 congruent curves in 153201–153400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert763
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (153258, (true, 1564458, 1, 1947385440), (false, 20979987, 17, 178669480815)),
   (153265, (true, 507964, 1, 345161538), (true, 723617331649, 794, 610037853529503993)),
   (153330, (true, 183750, 1, 43407000), (false, 36903740394, 731, 14052764432095704))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert763

#print axioms Rank2Cert763.on_curve
#print axioms Rank2Cert763.indep
#print axioms Rank2Cert763.count
