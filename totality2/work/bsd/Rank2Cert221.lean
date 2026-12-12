/-
  bsd/Rank2Cert221.lean — T39 cycle 585 (goal G299): rank ≥ 2 for 2 of the 5 congruent curves in 44801–45000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert221
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (44945, (false, 43264, 1, 2532816), (true, 3236629232087161, 259434, 65480255863798797080891)),
   (44970, (true, 108045, 1, 32292225), (false, 54150, 11, 1266152400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert221

#print axioms Rank2Cert221.on_curve
#print axioms Rank2Cert221.indep
#print axioms Rank2Cert221.count
