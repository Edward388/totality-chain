/-
  bsd/Rank2Cert748.lean — T39 cycle 1688 (goal G847): rank ≥ 2 for 4 of the 11 congruent curves in 150201–150400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert748
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (150202, (false, 307448336, 275, 199098522885288), (true, 371570074479409, 38320, 5764105292514960606423)),
   (150249, (false, 67766852, 171, 36162695744702), (true, 145775336025, 742, 45828685716800085)),
   (150265, (false, 11025, 1, 15735300), (false, 12020177465, 1999, 65819083138848600)),
   (150290, (false, 10620974, 9, 19387191824), (true, 606740110, 31, 14515681628400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert748

#print axioms Rank2Cert748.on_curve
#print axioms Rank2Cert748.indep
#print axioms Rank2Cert748.count
