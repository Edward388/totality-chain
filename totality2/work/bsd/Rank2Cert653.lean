/-
  bsd/Rank2Cert653.lean — T39 cycle 1498 (goal G836): rank ≥ 2 for 3 of the 8 congruent curves in 131201–131400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert653
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (131306, (true, 537993, 2, 85462917), (true, 51947982241, 556, 7388755063511025)),
   (131345, (true, 1221025, 2, 1217947575), (false, 8100, 1, 11798550)),
   (131370, (true, 3420150, 1, 6320437200), (true, 110949978570, 617, 32989159155888000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert653

#print axioms Rank2Cert653.on_curve
#print axioms Rank2Cert653.indep
#print axioms Rank2Cert653.count
