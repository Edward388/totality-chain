/-
  bsd/Rank2Cert704.lean — T39 cycle 1600 (goal G842): rank ≥ 2 for 2 of the 9 congruent curves in 141401–141600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert704
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (141491, (false, 665783363, 71, 6602023999536), (true, 3848093089, 36, 238437576119665)),
   (141585, (false, 21636015, 17, 161544828600), (true, 243516025, 31, 3151548035900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert704

#print axioms Rank2Cert704.on_curve
#print axioms Rank2Cert704.indep
#print axioms Rank2Cert704.count
