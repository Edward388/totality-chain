/-
  bsd/Rank2Cert688.lean — T39 cycle 1568 (goal G841): rank ≥ 2 for 3 of the 10 congruent curves in 138201–138400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert688
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (138201, (false, 60543, 1, 30568356), (true, 41430057756975001, 528699, 3047377178954937885592780)),
   (138210, (true, 18769666, 9, 65270136736), (true, 1253104, 3, 169795592)),
   (138385, (false, 3185, 1, 7807800), (true, 559232870091025, 30044, 12890676592568566076025))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert688

#print axioms Rank2Cert688.on_curve
#print axioms Rank2Cert688.indep
#print axioms Rank2Cert688.count
