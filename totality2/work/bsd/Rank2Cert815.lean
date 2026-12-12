/-
  bsd/Rank2Cert815.lean — T39 cycle 1952 (goal G858): rank ≥ 2 for 3 of the 5 congruent curves in 163601–163800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert815
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (163618, (true, 294185164, 15, 5006148935788), (false, 708277556, 235, 239734317999372)),
   (163699, (false, 170519443, 287, 176060544868104), (true, 1247713551894121, 5652, 44072584975873479084085)),
   (163785, (false, 23755649375, 693, 11557271269657000), (true, 443577660, 11, 9332986125150))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert815

#print axioms Rank2Cert815.on_curve
#print axioms Rank2Cert815.indep
#print axioms Rank2Cert815.count
