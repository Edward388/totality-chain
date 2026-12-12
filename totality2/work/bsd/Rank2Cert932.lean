/-
  bsd/Rank2Cert932.lean — T39 cycle 2214 (goal G879): rank ≥ 2 for 3 of the 6 congruent curves in 187001–187200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert932
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (187026, (true, 3133452, 1, 5536809684), (true, 10192368, 7, 14241934008)),
   (187153, (true, 2887705455625, 489, 4906560756800946700), (true, 76229553409, 285, 20624019251723452)),
   (187170, (true, 684030, 1, 544143600), (true, 861900, 1, 781080300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert932

#print axioms Rank2Cert932.on_curve
#print axioms Rank2Cert932.indep
#print axioms Rank2Cert932.count
