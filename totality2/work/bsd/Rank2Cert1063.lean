/-
  bsd/Rank2Cert1063.lean — T39 cycle 2482 (goal G892): rank ≥ 2 for 3 of the 9 congruent curves in 213201–213400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1063
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (213233, (false, 6005783, 24, 300636627445), (false, 7515195536, 825, 12564621884060812)),
   (213265, (true, 931225, 2, 360384075), (false, 207936, 1, 21603912)),
   (213378, (false, 156610058, 31, 1656508677560), (false, 5100173888, 827, 10415683411555760))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1063

#print axioms Rank2Cert1063.on_curve
#print axioms Rank2Cert1063.indep
#print axioms Rank2Cert1063.count
