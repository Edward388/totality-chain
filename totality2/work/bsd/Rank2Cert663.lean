/-
  bsd/Rank2Cert663.lean — T39 cycle 1518 (goal G837): rank ≥ 2 for 2 of the 7 congruent curves in 133201–133400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert663
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (133297, (false, 26520017, 33, 734959911320), (true, 4854623429041, 3140, 10296867080399725161)),
   (133315, (true, 16237900315, 237, 1836010548499400), (true, 10134322068025, 1308, 32253885135791836525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert663

#print axioms Rank2Cert663.on_curve
#print axioms Rank2Cert663.indep
#print axioms Rank2Cert663.count
