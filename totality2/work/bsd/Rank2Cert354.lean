/-
  bsd/Rank2Cert354.lean — T39 cycle 805 (goal G517): rank ≥ 2 for 3 of the 9 congruent curves in 71401–71600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert354
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (71435, (true, 479115, 1, 327927600), (true, 170466369100729, 1020, 2225655922632635274067)),
   (71466, (true, 10012722, 11, 15971765544), (true, 773162281998, 2833, 455869202204482488)),
   (71545, (true, 3045025, 4, 4923805425), (true, 1336299921, 40, 48669464155719))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert354

#print axioms Rank2Cert354.on_curve
#print axioms Rank2Cert354.indep
#print axioms Rank2Cert354.count
