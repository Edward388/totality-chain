/-
  bsd/Rank2Cert295.lean — T39 cycle 666 (goal G378): rank ≥ 2 for 2 of the 6 congruent curves in 59601–59800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert295
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (59690, (false, 6871635, 23, 80788928625), (false, 2357963915, 1669, 8073078091311525)),
   (59730, (true, 99405, 1, 25052175), (true, 12973356, 7, 45523506204))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert295

#print axioms Rank2Cert295.on_curve
#print axioms Rank2Cert295.indep
#print axioms Rank2Cert295.count
