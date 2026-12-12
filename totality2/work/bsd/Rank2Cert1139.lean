/-
  bsd/Rank2Cert1139.lean — T39 cycle 2634 (goal G900): rank ≥ 2 for 3 of the 4 congruent curves in 228401–228600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1139
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (228410, (false, 4374734, 9, 37599516136), (true, 601661404890, 1121, 410159600950117200)),
   (228417, (true, 466884348, 41, 5739175847790), (false, 30918543, 23, 649515120120)),
   (228514, (false, 11188350, 7, 1487628960), (true, 7435494, 5, 12977415528))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1139

#print axioms Rank2Cert1139.on_curve
#print axioms Rank2Cert1139.indep
#print axioms Rank2Cert1139.count
