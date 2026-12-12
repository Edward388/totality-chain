/-
  bsd/Rank2Cert508.lean — T39 cycle 1182 (goal G772): rank ≥ 2 for 2 of the 5 congruent curves in 102201–102400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert508
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (102201, (true, 10018833, 8, 24021361287), (true, 3648513, 4, 6229915263)),
   (102290, (true, 9870985, 6, 28773921275), (true, 3274959799225, 264, 5926631581593509075))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert508

#print axioms Rank2Cert508.on_curve
#print axioms Rank2Cert508.indep
#print axioms Rank2Cert508.count
