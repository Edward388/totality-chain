/-
  bsd/Rank2Cert773.lean — T39 cycle 1738 (goal G851): rank ≥ 2 for 4 of the 5 congruent curves in 155201–155400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert773
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (155210, (true, 2350726, 3, 2898780976), (false, 578531250, 937, 3277618318095000)),
   (155274, (true, 752703203380969, 67488, 7070051406095740593035), (true, 1472446122, 1, 56501387960976)),
   (155290, (false, 32400, 13, 4723918200), (true, 1376410, 1, 1604500800)),
   (155305, (true, 36162727225, 482, 461854042616475), (true, 985037552040573025801, 25917682, 30741837901840680051479753462499))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert773

#print axioms Rank2Cert773.on_curve
#print axioms Rank2Cert773.indep
#print axioms Rank2Cert773.count
