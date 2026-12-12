/-
  bsd/Rank2Cert82.lean — T39 cycle 430 (goal G145): rank ≥ 2 for 3 of the 7 congruent curves in 17001–17200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert82
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (17017, (false, 592900, 37, 17932319790), (true, 4938857, 2, 10974845805)),
   (17114, (true, 20812, 1, 1708476), (true, 5078214, 7, 11286591840)),
   (17121, (true, 7516119, 19, 11725145640), (true, 2875510407289, 7222, 4635011918600185915))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert82

#print axioms Rank2Cert82.on_curve
#print axioms Rank2Cert82.indep
#print axioms Rank2Cert82.count
