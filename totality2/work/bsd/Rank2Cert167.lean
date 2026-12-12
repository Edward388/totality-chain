/-
  bsd/Rank2Cert167.lean — T39 cycle 525 (goal G239): rank ≥ 2 for 4 of the 5 congruent curves in 34001–34200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert167
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (34026, (true, 62163117, 37, 324545368401), (true, 34668, 1, 1236492)),
   (34041, (false, 5103, 2, 9720081), (false, 7513573287, 1457, 6229947704932512)),
   (34099, (true, 48373, 1, 7546188), (true, 110314986769, 1266, 31827172536148015)),
   (34185, (true, 42135, 1, 5056200), (true, 1424685025, 89, 52794528625900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert167

#print axioms Rank2Cert167.on_curve
#print axioms Rank2Cert167.indep
#print axioms Rank2Cert167.count
