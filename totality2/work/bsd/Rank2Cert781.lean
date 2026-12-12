/-
  bsd/Rank2Cert781.lean — T39 cycle 1794 (goal G855): rank ≥ 2 for 2 of the 7 congruent curves in 156801–157000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert781
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (156819, (false, 152100, 1, 14890590), (true, 2518441333815889729, 765146, 3994008516539578091882740985)),
   (156954, (true, 214221, 1, 67479615), (true, 533022, 1, 371897064))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert781

#print axioms Rank2Cert781.on_curve
#print axioms Rank2Cert781.indep
#print axioms Rank2Cert781.count
