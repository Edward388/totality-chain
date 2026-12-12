/-
  bsd/Rank2Cert604.lean — T39 cycle 1392 (goal G815): rank ≥ 2 for 2 of the 5 congruent curves in 121401–121600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert604
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (121539, (true, 532257, 2, 158080329), (false, 809032037, 541, 1011534495120512)),
   (121555, (true, 1116796, 3, 237267206), (false, 358414355, 239, 131274974461800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert604

#print axioms Rank2Cert604.on_curve
#print axioms Rank2Cert604.indep
#print axioms Rank2Cert604.count
