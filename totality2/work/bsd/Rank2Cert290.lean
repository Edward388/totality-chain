/-
  bsd/Rank2Cert290.lean — T39 cycle 661 (goal G373): rank ≥ 2 for 3 of the 9 congruent curves in 58601–58800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert290
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (58674, (true, 63525, 1, 6136515), (true, 52161186, 19, 344263827600)),
   (58729, (true, 727529, 1, 618522960), (false, 179987456, 65, 2291457735072)),
   (58786, (false, 234650, 251, 1794037975080), (false, 40079702, 27, 96047200808))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert290

#print axioms Rank2Cert290.on_curve
#print axioms Rank2Cert290.indep
#print axioms Rank2Cert290.count
