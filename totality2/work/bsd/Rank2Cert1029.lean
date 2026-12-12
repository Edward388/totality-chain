/-
  bsd/Rank2Cert1029.lean — T39 cycle 2414 (goal G889): rank ≥ 2 for 2 of the 9 congruent curves in 206401–206600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1029
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (206555, (true, 10515477025, 22, 1078260858042825), (true, 394952328304, 669, 241313489212277692)),
   (206571, (true, 371918051921329, 24026, 6793863856899138506305), (true, 56331224300569, 5408, 420350533773838860925))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1029

#print axioms Rank2Cert1029.on_curve
#print axioms Rank2Cert1029.indep
#print axioms Rank2Cert1029.count
