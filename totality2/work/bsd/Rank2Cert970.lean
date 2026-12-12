/-
  bsd/Rank2Cert970.lean — T39 cycle 2296 (goal G883): rank ≥ 2 for 3 of the 7 congruent curves in 194601–194800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert970
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (194610, (true, 10417914, 5, 29733615288), (true, 145665585, 8, 1751628659625)),
   (194649, (true, 198927, 1, 18301284), (true, 243399, 1, 72095400)),
   (194755, (false, 73205, 21, 23237929000), (true, 8231763501025, 2698, 23264915319493288425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert970

#print axioms Rank2Cert970.on_curve
#print axioms Rank2Cert970.indep
#print axioms Rank2Cert970.count
