/-
  bsd/Rank2Cert114.lean — T39 cycle 465 (goal G182): rank ≥ 2 for 4 of the 5 congruent curves in 23401–23600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert114
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (23457, (false, 86247, 2, 10850805), (true, 62573303981299225, 1194, 15652497051620590061207285)),
   (23506, (true, 1421298, 1, 1694214192), (true, 62192, 1, 14359176)),
   (23529, (true, 7161372, 7, 18914377014), (true, 15190000, 11, 58152896900)),
   (23585, (false, 1782225, 389, 4764488628900), (true, 55625, 1, 11881500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert114

#print axioms Rank2Cert114.on_curve
#print axioms Rank2Cert114.indep
#print axioms Rank2Cert114.count
