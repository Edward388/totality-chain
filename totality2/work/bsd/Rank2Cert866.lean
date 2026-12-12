/-
  bsd/Rank2Cert866.lean — T39 cycle 2072 (goal G872): rank ≥ 2 for 4 of the 8 congruent curves in 173801–174000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert866
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (173810, (true, 510734, 1, 343213248), (true, 851764225, 58, 18076612742175)),
   (173859, (true, 257091, 1, 96028920), (false, 25036697759, 380, 293337077549039)),
   (173881, (true, 3616569, 1, 6869776320), (true, 252346219097281, 20493, 3837112861901551284680)),
   (173994, (false, 7557647, 12, 65671221833), (true, 6903454, 5, 14084778392))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert866

#print axioms Rank2Cert866.on_curve
#print axioms Rank2Cert866.indep
#print axioms Rank2Cert866.count
