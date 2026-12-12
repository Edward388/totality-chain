/-
  bsd/Rank2Cert422.lean — T39 cycle 992 (goal G652): rank ≥ 2 for 3 of the 9 congruent curves in 85001–85200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert422
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (85090, (true, 365257334, 7, 6980236233048), (false, 3661971086, 309, 438872550124112)),
   (85115, (true, 1102725, 1, 1154524800), (true, 895646949412795721089, 10358558, 26802956228853227312130702834087)),
   (85195, (false, 1936, 1, 3747612), (true, 5807202025, 38, 442438519197075))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert422

#print axioms Rank2Cert422.on_curve
#print axioms Rank2Cert422.indep
#print axioms Rank2Cert422.count
