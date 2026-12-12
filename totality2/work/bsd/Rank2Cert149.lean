/-
  bsd/Rank2Cert149.lean — T39 cycle 504 (goal G220): rank ≥ 2 for 4 of the 9 congruent curves in 30401–30600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert149
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (30435, (false, 1368900, 1013, 36540800577450), (false, 88935, 2, 24792075)),
   (30530, (true, 83205, 1, 22326675), (false, 7225031, 18, 18160036147)),
   (30545, (true, 14958513025, 418, 1709096452486425), (true, 53830233674281, 9042, 394522290915774724621)),
   (30595, (true, 18313555100, 757, 716086945449150), (true, 748843225, 2, 20492094578475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert149

#print axioms Rank2Cert149.on_curve
#print axioms Rank2Cert149.indep
#print axioms Rank2Cert149.count
