/-
  bsd/Rank2Cert684.lean — T39 cycle 1560 (goal G840): rank ≥ 2 for 3 of the 8 congruent curves in 137401–137600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert684
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (137410, (true, 3192140, 1, 5697969900), (false, 80451287735, 5198, 1052823096873673125)),
   (137514, (true, 4615104, 5, 6614597808), (true, 289132, 1, 136759436)),
   (137555, (true, 167445, 1, 39070500), (true, 37511031390625, 998, 229739468249386655625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert684

#print axioms Rank2Cert684.on_curve
#print axioms Rank2Cert684.indep
#print axioms Rank2Cert684.count
