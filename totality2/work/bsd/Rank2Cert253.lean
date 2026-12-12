/-
  bsd/Rank2Cert253.lean — T39 cycle 621 (goal G334): rank ≥ 2 for 3 of the 8 congruent curves in 51201–51400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert253
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (51330, (true, 525625, 2, 350802125), (true, 53100, 1, 3132900)),
   (51339, (false, 20736, 1, 6762960), (true, 42047924475, 251, 8596628744992020)),
   (51395, (true, 46677401555, 757, 7823762376152100), (true, 79910809225, 502, 22290908237938275))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert253

#print axioms Rank2Cert253.on_curve
#print axioms Rank2Cert253.indep
#print axioms Rank2Cert253.count
