/-
  bsd/Rank2Cert615.lean — T39 cycle 1414 (goal G820): rank ≥ 2 for 2 of the 6 congruent curves in 123601–123800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert615
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (123618, (false, 5743650, 7, 4610651760), (true, 244660028959752025, 405808, 120596834198405373837441245)),
   (123682, (true, 107727022, 27, 611889484960), (false, 110241553172, 1611, 100096065856951100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert615

#print axioms Rank2Cert615.on_curve
#print axioms Rank2Cert615.indep
#print axioms Rank2Cert615.count
