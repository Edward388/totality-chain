/-
  bsd/Rank2Cert532.lean — T39 cycle 1234 (goal G780): rank ≥ 2 for 2 of the 4 congruent curves in 107001–107200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert532
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (107066, (true, 5778113, 4, 13264813023), (true, 134329257, 26, 1311570460299)),
   (107139, (true, 111747, 1, 10616544), (false, 2925839, 20, 73133824841))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert532

#print axioms Rank2Cert532.on_curve
#print axioms Rank2Cert532.indep
#print axioms Rank2Cert532.count
