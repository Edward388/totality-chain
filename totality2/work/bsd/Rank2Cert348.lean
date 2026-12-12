/-
  bsd/Rank2Cert348.lean — T39 cycle 788 (goal G499): rank ≥ 2 for 4 of the 7 congruent curves in 70201–70400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert348
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (70273, (false, 48223, 1, 11224920), (true, 73017025, 31, 237247618320)),
   (70330, (false, 2704, 1, 3654456), (false, 388393850, 903, 1130166239597200)),
   (70345, (true, 89971255, 17, 831334396200), (true, 1046199025, 82, 30183337881825)),
   (70370, (false, 17113519, 28, 216972311079), (true, 498857580, 41, 10824261267300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert348

#print axioms Rank2Cert348.on_curve
#print axioms Rank2Cert348.indep
#print axioms Rank2Cert348.count
