/-
  bsd/Rank2Cert133.lean — T39 cycle 485 (goal G202): rank ≥ 2 for 6 of the 10 congruent curves in 27201–27400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert133
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (27202, (false, 567, 2, 2590875), (false, 40449843, 47, 282611391825)),
   (27258, (true, 54208, 1, 10909360), (false, 24915275, 37, 138664398565)),
   (27265, (true, 42025, 1, 6555900), (false, 19804025, 47, 253122794700)),
   (27313, (true, 187804188, 1, 2573699893050), (true, 17932691569, 5, 2401420524338628)),
   (27354, (true, 37446, 1, 4948560), (true, 884446, 1, 831379240)),
   (27370, (true, 129430, 1, 45511200), (true, 47600, 1, 8496600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert133

#print axioms Rank2Cert133.on_curve
#print axioms Rank2Cert133.indep
#print axioms Rank2Cert133.count
