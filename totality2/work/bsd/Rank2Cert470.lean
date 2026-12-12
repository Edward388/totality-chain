/-
  bsd/Rank2Cert470.lean — T39 cycle 1098 (goal G724): rank ≥ 2 for 2 of the 8 congruent curves in 94601–94800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert470
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (94737, (true, 303130628329, 1785, 15304583136698108), (true, 529257807, 67, 7247879498340)),
   (94785, (true, 133225, 1, 34171300), (true, 5061519, 5, 10062299772))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert470

#print axioms Rank2Cert470.on_curve
#print axioms Rank2Cert470.indep
#print axioms Rank2Cert470.count
