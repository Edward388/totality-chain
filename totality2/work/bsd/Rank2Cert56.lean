/-
  bsd/Rank2Cert56.lean — T39 cycle 397 (goal G117): rank ≥ 2 for 2 of the 4 congruent curves in 11801–12000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert56
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (11914, (false, 567, 2, 1134693), (true, 19573, 1, 2172603)),
   (11978, (true, 319225, 2, 178319085), (false, 262946250, 191, 5659263086400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert56

#print axioms Rank2Cert56.on_curve
#print axioms Rank2Cert56.indep
#print axioms Rank2Cert56.count
