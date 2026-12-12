/-
  bsd/Rank2Cert128.lean — T39 cycle 480 (goal G197): rank ≥ 2 for 3 of the 8 congruent curves in 26201–26400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert128
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (26265, (true, 811801, 1, 731049776), (true, 69360, 1, 16906500)),
   (26329, (true, 70344873, 7, 589896235032), (false, 11417, 991, 2762852335152)),
   (26385, (true, 46411215, 17, 311883364800), (true, 7403742025, 489, 333354095164900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert128

#print axioms Rank2Cert128.on_curve
#print axioms Rank2Cert128.indep
#print axioms Rank2Cert128.count
