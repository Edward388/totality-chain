/-
  bsd/Rank2Cert872.lean — T39 cycle 2084 (goal G873): rank ≥ 2 for 2 of the 4 congruent curves in 175001–175200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert872
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (175026, (true, 82349733, 17, 589706438013), (false, 256251518, 83, 18860613892064)),
   (175130, (true, 1687805, 1, 2180885175), (true, 7390486, 3, 19629130816))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert872

#print axioms Rank2Cert872.on_curve
#print axioms Rank2Cert872.indep
#print axioms Rank2Cert872.count
