/-
  bsd/Rank2Cert54.lean — T39 cycle 395 (goal G115): rank ≥ 2 for 3 of the 7 congruent curves in 11401–11600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert54
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (11401, (false, 76176, 5, 75805332), (true, 47694772582386241, 1074505, 10011575939846499043306164)),
   (11571, (true, 409948, 3, 253867922), (true, 47937, 2, 2732409)),
   (11577, (true, 485809, 5, 271958248), (true, 7883937, 13, 21444308640))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert54

#print axioms Rank2Cert54.on_curve
#print axioms Rank2Cert54.indep
#print axioms Rank2Cert54.count
