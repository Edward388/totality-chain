/-
  bsd/Rank2Cert1112.lean — T39 cycle 2580 (goal G897): rank ≥ 2 for 1 of the 4 congruent curves in 223001–223200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1112
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (223034, (true, 134242124, 17, 1364344870020), (true, 20908210813, 61, 3020876097634857))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1112

#print axioms Rank2Cert1112.on_curve
#print axioms Rank2Cert1112.indep
#print axioms Rank2Cert1112.count
