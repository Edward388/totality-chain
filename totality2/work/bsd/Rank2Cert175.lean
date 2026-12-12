/-
  bsd/Rank2Cert175.lean — T39 cycle 534 (goal G248): rank ≥ 2 for 2 of the 6 congruent curves in 35601–35800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert175
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (35651, (true, 142373, 1, 52009188), (false, 30387110404, 2039, 25288709564777610)),
   (35689, (true, 14311289, 20, 3821114163), (true, 17183459957975809, 277909, 2223337266994701368055480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert175

#print axioms Rank2Cert175.on_curve
#print axioms Rank2Cert175.indep
#print axioms Rank2Cert175.count
