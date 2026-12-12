/-
  bsd/Rank2Cert824.lean — T39 cycle 1970 (goal G859): rank ≥ 2 for 3 of the 3 congruent curves in 165401–165600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert824
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (165410, (true, 1642285, 1, 2093913375), (false, 53578679, 18, 9017427419)),
   (165570, (true, 167445, 1, 10225125), (true, 1591350, 1, 1996572600)),
   (165594, (true, 446988, 1, 277579548), (true, 15011568, 1, 58158428328))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert824

#print axioms Rank2Cert824.on_curve
#print axioms Rank2Cert824.indep
#print axioms Rank2Cert824.count
