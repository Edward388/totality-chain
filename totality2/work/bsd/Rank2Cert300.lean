/-
  bsd/Rank2Cert300.lean — T39 cycle 672 (goal G384): rank ≥ 2 for 3 of the 8 congruent curves in 60601–60800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert300
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (60634, (true, 635166, 1, 503898360), (true, 3978250558, 39, 250854253789112)),
   (60697, (true, 77372, 1, 13346670), (true, 98160319792921, 39530, 250567733302392833781)),
   (60721, (false, 21689, 3, 80419040), (true, 3291354295681, 633, 5971041437587206920))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert300

#print axioms Rank2Cert300.on_curve
#print axioms Rank2Cert300.indep
#print axioms Rank2Cert300.count
