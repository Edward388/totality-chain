/-
  bsd/Rank2Cert155.lean — T39 cycle 510 (goal G226): rank ≥ 2 for 4 of the 8 congruent curves in 31601–31800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert155
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (31609, (false, 484416, 5, 434538552), (true, 12554791156394009329, 13259909, 39889022993526806425212274920)),
   (31681, (false, 435600, 17, 6035991060), (true, 3416985523081, 7055, 5603545532651150604)),
   (31746, (true, 99372, 1, 29683836), (true, 72077850, 1, 611931336120)),
   (31785, (true, 70225, 1, 16594300), (true, 1560000, 7, 111033000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert155

#print axioms Rank2Cert155.on_curve
#print axioms Rank2Cert155.indep
#print axioms Rank2Cert155.count
