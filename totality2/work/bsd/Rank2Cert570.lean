/-
  bsd/Rank2Cert570.lean — T39 cycle 1324 (goal G786): rank ≥ 2 for 2 of the 8 congruent curves in 114601–114800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert570
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (114699, (true, 1590121, 2, 1919866195), (true, 1356277, 1, 1573852384)),
   (114730, (true, 46893429, 7, 318804517317), (true, 3418954, 1, 6318226992))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert570

#print axioms Rank2Cert570.on_curve
#print axioms Rank2Cert570.indep
#print axioms Rank2Cert570.count
