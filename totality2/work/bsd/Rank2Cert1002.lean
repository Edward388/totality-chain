/-
  bsd/Rank2Cert1002.lean — T39 cycle 2360 (goal G886): rank ≥ 2 for 3 of the 4 congruent curves in 201001–201200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1002
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (201066, (false, 23976143, 12, 79476499241), (true, 205437, 1, 19105641)),
   (201090, (false, 6678150, 121, 7608309697800), (false, 166410, 1, 46053000)),
   (201091, (true, 312038389, 27, 4865878632160), (true, 201006065569, 330, 89582041423887497))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1002

#print axioms Rank2Cert1002.on_curve
#print axioms Rank2Cert1002.indep
#print axioms Rank2Cert1002.count
