/-
  bsd/Rank2Cert678.lean — T39 cycle 1548 (goal G840): rank ≥ 2 for 2 of the 9 congruent curves in 136201–136400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert678
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (136218, (true, 212268, 1, 75004020), (false, 8882471, 10, 30779233667)),
   (136290, (false, 54150, 1, 29104200), (true, 152460, 1, 26680500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert678

#print axioms Rank2Cert678.on_curve
#print axioms Rank2Cert678.indep
#print axioms Rank2Cert678.count
