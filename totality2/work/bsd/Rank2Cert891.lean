/-
  bsd/Rank2Cert891.lean — T39 cycle 2128 (goal G875): rank ≥ 2 for 2 of the 5 congruent curves in 178801–179000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert891
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (178849, (false, 214775, 54, 241693996445), (true, 1497767401, 90, 14718719775149)),
   (178986, (false, 8000067, 7, 10165606263), (true, 77381614, 7, 676315306360))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert891

#print axioms Rank2Cert891.on_curve
#print axioms Rank2Cert891.indep
#print axioms Rank2Cert891.count
