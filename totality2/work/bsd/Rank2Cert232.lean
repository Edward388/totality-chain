/-
  bsd/Rank2Cert232.lean — T39 cycle 598 (goal G311): rank ≥ 2 for 4 of the 12 congruent curves in 47001–47200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert232
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (47010, (false, 453690, 19, 11426725800), (true, 16600560, 17, 38867560200)),
   (47019, (false, 2061723, 7, 1476502056), (true, 57980188, 31, 276646947038)),
   (47066, (true, 537352522, 99, 6388660898704), (true, 3368595284239201, 171592, 178201286852700710755695)),
   (47090, (true, 65219650, 37, 79828851600), (true, 46527746265625, 8132, 316659953445220831875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert232

#print axioms Rank2Cert232.on_curve
#print axioms Rank2Cert232.indep
#print axioms Rank2Cert232.count
