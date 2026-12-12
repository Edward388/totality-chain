/-
  bsd/Rank2Cert717.lean — T39 cycle 1626 (goal G844): rank ≥ 2 for 4 of the 8 congruent curves in 144001–144200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert717
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (144105, (true, 471900, 1, 308686950), (true, 186783874225, 1043, 43889899553086600)),
   (144129, (true, 1133335761, 71, 29282187258360), (true, 334964295121, 57, 193864080967895800)),
   (144155, (true, 216237025, 38, 860957383575), (true, 893561855175025, 6132, 26710310773226672540425)),
   (144194, (false, 82944, 1, 33969600), (false, 4802, 1, 9986592))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert717

#print axioms Rank2Cert717.on_curve
#print axioms Rank2Cert717.indep
#print axioms Rank2Cert717.count
