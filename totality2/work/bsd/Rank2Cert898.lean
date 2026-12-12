/-
  bsd/Rank2Cert898.lean — T39 cycle 2144 (goal G876): rank ≥ 2 for 3 of the 6 congruent curves in 180201–180400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert898
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (180219, (false, 46656, 1, 37600200), (true, 77115049297, 358, 20431389395431729)),
   (180251, (true, 485394493131, 859, 325232383282310100), (true, 1662471004, 15, 67764439345742)),
   (180265, (true, 7876133538025, 3963, 20626548238165849100), (false, 711564111, 64, 5258460711063))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert898

#print axioms Rank2Cert898.on_curve
#print axioms Rank2Cert898.indep
#print axioms Rank2Cert898.count
