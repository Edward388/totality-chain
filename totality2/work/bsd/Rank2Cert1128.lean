/-
  bsd/Rank2Cert1128.lean — T39 cycle 2612 (goal G899): rank ≥ 2 for 2 of the 7 congruent curves in 226201–226400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1128
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (226226, (true, 2785337, 2, 4396379469), (true, 86120577, 16, 591511143231)),
   (226290, (true, 229900, 1, 19457900), (false, 106950899604, 3467, 888851658318561756))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1128

#print axioms Rank2Cert1128.on_curve
#print axioms Rank2Cert1128.indep
#print axioms Rank2Cert1128.count
