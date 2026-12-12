/-
  bsd/Rank2Cert234.lean — T39 cycle 600 (goal G313): rank ≥ 2 for 5 of the 10 congruent curves in 47401–47600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert234
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (47410, (true, 10020010, 9, 29295866600), (true, 3500296910, 223, 153066761469600)),
   (47523, (false, 5235123, 151, 2479226010120), (false, 2691072, 31, 74788464960)),
   (47561, (false, 1230848631, 161, 2450373652560), (true, 1432833029433961, 163649, 24839618230322868283080)),
   (47571, (false, 170973, 23, 10405230264), (true, 18039735677041, 13002, 68585848854875649505)),
   (47586, (true, 4201164, 7, 7162984620), (true, 26957469, 5, 139828391703))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert234

#print axioms Rank2Cert234.on_curve
#print axioms Rank2Cert234.indep
#print axioms Rank2Cert234.count
