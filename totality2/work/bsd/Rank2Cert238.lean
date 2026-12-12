/-
  bsd/Rank2Cert238.lean — T39 cycle 605 (goal G318): rank ≥ 2 for 3 of the 10 congruent curves in 48201–48400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert238
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (48202, (true, 6429698, 7, 15163831320), (true, 89100, 1, 22368060)),
   (48290, (true, 48510, 1, 1016400), (true, 93175331110, 331, 28395541549224600)),
   (48345, (true, 75547120, 39, 150622070500), (true, 15762452145, 274, 1925775106365825))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert238

#print axioms Rank2Cert238.on_curve
#print axioms Rank2Cert238.indep
#print axioms Rank2Cert238.count
