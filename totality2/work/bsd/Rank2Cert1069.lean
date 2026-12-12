/-
  bsd/Rank2Cert1069.lean — T39 cycle 2494 (goal G893): rank ≥ 2 for 2 of the 5 congruent curves in 214401–214600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1069
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (214403, (false, 4900, 1, 15004290), (true, 30047049, 10, 115390683843)),
   (214489, (true, 470492, 1, 287235366), (false, 1896466943, 96, 24281024114431))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1069

#print axioms Rank2Cert1069.on_curve
#print axioms Rank2Cert1069.indep
#print axioms Rank2Cert1069.count
