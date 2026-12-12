/-
  bsd/Rank2Cert1102.lean — T39 cycle 2560 (goal G896): rank ≥ 2 for 1 of the 3 congruent curves in 221001–221200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1102
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (221154, (false, 32798, 1, 39608576), (true, 154073694, 17, 1740151853280))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1102

#print axioms Rank2Cert1102.on_curve
#print axioms Rank2Cert1102.indep
#print axioms Rank2Cert1102.count
