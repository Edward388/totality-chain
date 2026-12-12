/-
  bsd/Rank2Cert196.lean — T39 cycle 557 (goal G271): rank ≥ 2 for 3 of the 4 congruent curves in 39801–40000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert196
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (39817, (true, 82194622515625, 4629, 745146575729671314500), (true, 11454467958025, 16296, 14906880042045181595)),
   (39889, (true, 97523633, 49, 181637084112), (true, 798006001, 47, 22405025413680)),
   (39963, (false, 131061, 5, 358562988), (false, 251424173, 461, 134608678684480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert196

#print axioms Rank2Cert196.on_curve
#print axioms Rank2Cert196.indep
#print axioms Rank2Cert196.count
