/-
  bsd/Rank2Cert4.lean — T39 cycle 326 (goal G61): rank ≥ 2 for 8 of the 8 congruent curves in 1401–1600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert4
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (1411, (true, 395641, 16, 101530035), (true, 106097, 4, 33767049)),
   (1419, (true, 5547, 1, 399384), (true, 52371, 5, 8816544)),
   (1434, (true, 28812, 1, 4884516), (true, 5766, 1, 424080)),
   (1443, (false, 1166400, 277, 119570907240), (true, 4107, 1, 246420)),
   (1482, (true, 212268, 1, 97794900), (true, 4693, 1, 305045)),
   (1513, (true, 2289169, 35, 2032782072), (true, 134657, 8, 34337535)),
   (1561, (true, 94192, 3, 28584836), (true, 3802183, 47, 3123630048)),
   (1595, (true, 3115225, 38, 3702290475), (true, 4205, 1, 252300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert4

#print axioms Rank2Cert4.on_curve
#print axioms Rank2Cert4.indep
#print axioms Rank2Cert4.count
