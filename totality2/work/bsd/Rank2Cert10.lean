/-
  bsd/Rank2Cert10.lean — T39 cycle 333 (goal G68): rank ≥ 2 for 5 of the 5 congruent curves in 2601–2800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert10
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (2611, (true, 139129, 6, 38260475), (false, 668367, 16, 6616617)),
   (2698, (true, 6498, 1, 476520), (true, 357446582, 79, 6750474851520)),
   (2706, (true, 19602, 1, 2718144), (true, 55473, 2, 12814263)),
   (2730, (true, 3150, 1, 88200), (true, 11466, 1, 1192464)),
   (2777, (true, 120495765625, 6424, 12922792024594125), (true, 2925572863759225, 819007, 122019707400536910179160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert10

#print axioms Rank2Cert10.on_curve
#print axioms Rank2Cert10.indep
#print axioms Rank2Cert10.count
