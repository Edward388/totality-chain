/-
  bsd/Rank2Cert490.lean — T39 cycle 1142 (goal G755): rank ≥ 2 for 2 of the 10 congruent curves in 98601–98800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert490
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (98714, (false, 94178, 1, 9077544), (true, 153164, 1, 45832380)),
   (98769, (false, 16400, 1, 12473020), (false, 6204161, 9, 12581209160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert490

#print axioms Rank2Cert490.on_curve
#print axioms Rank2Cert490.indep
#print axioms Rank2Cert490.count
