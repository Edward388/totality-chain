/-
  bsd/Rank2Cert177.lean — T39 cycle 536 (goal G250): rank ≥ 2 for 5 of the 11 congruent curves in 36001–36200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert177
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (36010, (true, 37597210, 3, 230524607600), (true, 102713199121, 1518, 19400931836410969)),
   (36051, (false, 13725, 11, 511042140), (true, 1797200316409, 2390, 2393453047740191173)),
   (36114, (true, 39936, 1, 3407040), (false, 441249588, 313, 73739873873484)),
   (36121, (true, 776161, 3, 620928800), (true, 18869545400281, 33, 81967588090011138160)),
   (36186, (true, 318828, 1, 178862508), (false, 7897428, 23, 49003130484))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert177

#print axioms Rank2Cert177.on_curve
#print axioms Rank2Cert177.indep
#print axioms Rank2Cert177.count
