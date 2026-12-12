/-
  bsd/Rank2Cert326.lean — T39 cycle 717 (goal G430): rank ≥ 2 for 2 of the 6 congruent curves in 65801–66000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert326
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (65858, (true, 61305417, 26, 329997310245), (true, 63379170738, 683, 13955966767379520)),
   (65969, (true, 337477601, 23, 6166418015400), (false, 56142272241, 1231, 19598282017064520))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert326

#print axioms Rank2Cert326.on_curve
#print axioms Rank2Cert326.indep
#print axioms Rank2Cert326.count
