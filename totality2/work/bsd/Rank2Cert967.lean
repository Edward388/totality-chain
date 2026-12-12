/-
  bsd/Rank2Cert967.lean — T39 cycle 2290 (goal G883): rank ≥ 2 for 1 of the 7 congruent curves in 194001–194200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert967
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (194090, (true, 89126155642225, 5068, 840092952324689069175), (true, 16104879025, 288, 57061481077225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert967

#print axioms Rank2Cert967.on_curve
#print axioms Rank2Cert967.indep
#print axioms Rank2Cert967.count
