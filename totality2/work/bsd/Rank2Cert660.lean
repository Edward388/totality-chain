/-
  bsd/Rank2Cert660.lean — T39 cycle 1512 (goal G837): rank ≥ 2 for 2 of the 4 congruent curves in 132601–132800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert660
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (132634, (true, 146412, 1, 23725716), (true, 58768150, 3, 450425967040)),
   (132641, (true, 1103103, 1, 1150168728), (true, 8488513, 1, 24728307912))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert660

#print axioms Rank2Cert660.on_curve
#print axioms Rank2Cert660.indep
#print axioms Rank2Cert660.count
