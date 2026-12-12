/-
  bsd/Rank2Cert212.lean — T39 cycle 576 (goal G290): rank ≥ 2 for 4 of the 7 congruent curves in 43001–43200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert212
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (43010, (true, 9883885, 9, 29079346175), (true, 2376990, 1, 3664122000)),
   (43035, (false, 88935, 2, 43953525), (true, 57475, 1, 9133300)),
   (43043, (true, 629563, 3, 393763040), (true, 117612017600, 1207, 34123393727798760)),
   (43194, (true, 44652, 1, 2391444), (true, 705894, 1, 591963120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert212

#print axioms Rank2Cert212.on_curve
#print axioms Rank2Cert212.indep
#print axioms Rank2Cert212.count
