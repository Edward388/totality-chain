/-
  bsd/Rank2Cert1091.lean — T39 cycle 2538 (goal G895): rank ≥ 2 for 2 of the 4 congruent curves in 218801–219000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1091
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (218922, (true, 5678704, 5, 3608816392), (false, 1986720467, 233, 522294589286065)),
   (218946, (false, 2698094, 5, 7822776304), (true, 219102, 1, 3869424))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1091

#print axioms Rank2Cert1091.on_curve
#print axioms Rank2Cert1091.indep
#print axioms Rank2Cert1091.count
