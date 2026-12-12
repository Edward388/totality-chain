/-
  bsd/Rank2Cert1056.lean — T39 cycle 2468 (goal G891): rank ≥ 2 for 2 of the 6 congruent curves in 211801–212000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1056
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (211890, (true, 1018081, 2, 569107279), (true, 212940, 1, 9746100)),
   (211915, (true, 11560112797741225, 208832, 746655132448341518258325), (true, 577058589185, 1262, 355564297770591975))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1056

#print axioms Rank2Cert1056.on_curve
#print axioms Rank2Cert1056.indep
#print axioms Rank2Cert1056.count
