/-
  bsd/Rank2Cert928.lean — T39 cycle 2206 (goal G879): rank ≥ 2 for 2 of the 4 congruent curves in 186201–186400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert928
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (186321, (false, 5609375, 8, 24922363375), (true, 13584863635225, 5263, 46316627426212047980)),
   (186361, (true, 2785561, 1, 4638685080), (true, 6340107712, 129, 440313711753896))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert928

#print axioms Rank2Cert928.on_curve
#print axioms Rank2Cert928.indep
#print axioms Rank2Cert928.count
