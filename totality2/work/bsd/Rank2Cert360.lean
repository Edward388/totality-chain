/-
  bsd/Rank2Cert360.lean — T39 cycle 825 (goal G536): rank ≥ 2 for 3 of the 9 congruent curves in 72601–72800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert360
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (72610, (true, 4973785, 8, 3954159075), (true, 351417768025, 1584, 178141565735533475)),
   (72611, (true, 78038172, 19, 649329743586), (true, 29413769, 2, 159516217245)),
   (72651, (false, 5905227, 43, 326119498812), (true, 71431790703289, 7456, 602756642002103159725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert360

#print axioms Rank2Cert360.on_curve
#print axioms Rank2Cert360.indep
#print axioms Rank2Cert360.count
