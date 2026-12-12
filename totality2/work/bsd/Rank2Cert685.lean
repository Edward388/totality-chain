/-
  bsd/Rank2Cert685.lean — T39 cycle 1562 (goal G840): rank ≥ 2 for 2 of the 8 congruent curves in 137601–137800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert685
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (137609, (true, 139159, 1, 7726440), (true, 351221593, 7, 6580998066168)),
   (137643, (true, 879307, 1, 814373560), (true, 19121025, 8, 74209790655))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert685

#print axioms Rank2Cert685.on_curve
#print axioms Rank2Cert685.indep
#print axioms Rank2Cert685.count
