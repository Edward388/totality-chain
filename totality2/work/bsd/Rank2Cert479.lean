/-
  bsd/Rank2Cert479.lean — T39 cycle 1118 (goal G734): rank ≥ 2 for 3 of the 9 congruent curves in 96401–96600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert479
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (96441, (true, 975207, 1, 958321224), (true, 25597308, 13, 99860916078)),
   (96459, (false, 68651, 69, 120327353740), (false, 3550272, 7, 5879023128)),
   (96585, (false, 42135, 1, 17839800), (true, 1307054860225, 418, 1494185518477106425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert479

#print axioms Rank2Cert479.on_curve
#print axioms Rank2Cert479.indep
#print axioms Rank2Cert479.count
