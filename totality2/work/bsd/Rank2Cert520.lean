/-
  bsd/Rank2Cert520.lean — T39 cycle 1208 (goal G779): rank ≥ 2 for 2 of the 5 congruent curves in 104601–104800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert520
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (104601, (true, 607257, 2, 342965259), (true, 593648653081420225, 2323706, 140842079520484581050635655)),
   (104610, (false, 2944656, 17, 51631938072), (false, 54150, 1, 20827800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert520

#print axioms Rank2Cert520.on_curve
#print axioms Rank2Cert520.indep
#print axioms Rank2Cert520.count
