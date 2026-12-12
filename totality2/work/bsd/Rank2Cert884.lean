/-
  bsd/Rank2Cert884.lean — T39 cycle 2114 (goal G874): rank ≥ 2 for 1 of the 10 congruent curves in 177401–177600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert884
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (177474, (true, 1885026, 1, 2576574000), (true, 2116294653001, 2150, 2837950312103948251))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert884

#print axioms Rank2Cert884.on_curve
#print axioms Rank2Cert884.indep
#print axioms Rank2Cert884.count
