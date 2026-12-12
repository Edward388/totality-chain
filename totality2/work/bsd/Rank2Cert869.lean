/-
  bsd/Rank2Cert869.lean — T39 cycle 2078 (goal G873): rank ≥ 2 for 3 of the 7 congruent curves in 174401–174600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert869
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (174426, (false, 117978, 1, 44128224), (true, 217629401514, 395, 100728836015987088)),
   (174529, (true, 6061712449, 34, 471685263095865), (true, 445414144796569, 36206, 8065552684038302211915)),
   (174585, (false, 381924, 13, 18232478874), (true, 178215, 1, 15107400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert869

#print axioms Rank2Cert869.on_curve
#print axioms Rank2Cert869.indep
#print axioms Rank2Cert869.count
