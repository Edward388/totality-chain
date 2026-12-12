/-
  bsd/Rank2Cert1159.lean — T39 cycle 2674 (goal G902): rank ≥ 2 for 1 of the 6 congruent curves in 232401–232600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1159
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (232410, (false, 29274135, 38, 1808862108075), (false, 277444835, 69, 17841900203225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1159

#print axioms Rank2Cert1159.on_curve
#print axioms Rank2Cert1159.indep
#print axioms Rank2Cert1159.count
