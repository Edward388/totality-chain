/-
  bsd/Rank2Cert1187.lean — T39 cycle 2742 (goal G905): rank ≥ 2 for 2 of the 9 congruent curves in 238001–238200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1187
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (238051, (false, 465055723, 107, 57912683196984), (false, 86465808, 233, 120169522042284)),
   (238097, (true, 7431103260025, 1428, 20213940555035050445), (true, 256380717443449, 28300, 2744000501496803782707))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1187

#print axioms Rank2Cert1187.on_curve
#print axioms Rank2Cert1187.indep
#print axioms Rank2Cert1187.count
