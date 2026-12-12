/-
  bsd/Rank2Cert95.lean — T39 cycle 445 (goal G162): rank ≥ 2 for 5 of the 7 congruent curves in 19601–19800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert95
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (19610, (true, 28090, 1, 3370800), (false, 15185984, 655, 32785435365936)),
   (19642, (true, 599886, 5, 266882616), (true, 1137613534, 135, 36420845754952)),
   (19721, (true, 34225, 1, 5174820), (true, 806592591025, 6177, 260904812804466740)),
   (19762, (true, 2381321, 10, 2050317381), (false, 61024400, 57, 155948454440)),
   (19778, (true, 53564218, 9, 391848172840), (false, 230702, 21, 4187884240))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert95

#print axioms Rank2Cert95.on_curve
#print axioms Rank2Cert95.indep
#print axioms Rank2Cert95.count
