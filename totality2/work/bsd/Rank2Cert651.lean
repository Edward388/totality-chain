/-
  bsd/Rank2Cert651.lean — T39 cycle 1494 (goal G836): rank ≥ 2 for 1 of the 5 congruent curves in 130801–131000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert651
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (130913, (false, 150553143, 83, 10910547669840), (true, 37847757025, 207, 7281771067043720))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert651

#print axioms Rank2Cert651.on_curve
#print axioms Rank2Cert651.indep
#print axioms Rank2Cert651.count
