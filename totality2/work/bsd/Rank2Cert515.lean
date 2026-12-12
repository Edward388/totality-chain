/-
  bsd/Rank2Cert515.lean — T39 cycle 1196 (goal G772): rank ≥ 2 for 2 of the 6 congruent curves in 103601–103800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert515
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (103610, (true, 6352090, 1, 16007266800), (true, 6235013994001, 6956, 9256620551216898951)),
   (103785, (true, 243049, 1, 108349568), (true, 801975, 1, 712153800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert515

#print axioms Rank2Cert515.on_curve
#print axioms Rank2Cert515.indep
#print axioms Rank2Cert515.count
