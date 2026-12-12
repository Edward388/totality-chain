/-
  bsd/Rank2Cert1105.lean — T39 cycle 2566 (goal G896): rank ≥ 2 for 2 of the 9 congruent curves in 221601–221800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1105
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (221730, (true, 907926, 1, 838923624), (true, 131122474530, 257, 47183465896444800)),
   (221746, (true, 2044242, 1, 2905549296), (true, 88147828609, 252, 25834720301180225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1105

#print axioms Rank2Cert1105.on_curve
#print axioms Rank2Cert1105.indep
#print axioms Rank2Cert1105.count
