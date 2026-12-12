/-
  bsd/Rank2Cert413.lean — T39 cycle 974 (goal G640): rank ≥ 2 for 2 of the 7 congruent curves in 83201–83400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert413
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (83265, (true, 93025, 1, 12651400), (true, 145119, 1, 45277128)),
   (83345, (true, 197500, 1, 79572750), (true, 20367033610225, 4202, 91675870522031568225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert413

#print axioms Rank2Cert413.on_curve
#print axioms Rank2Cert413.indep
#print axioms Rank2Cert413.count
