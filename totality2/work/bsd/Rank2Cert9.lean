/-
  bsd/Rank2Cert9.lean — T39 cycle 332 (goal G67): rank ≥ 2 for 5 of the 6 congruent curves in 2401–2600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert9
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (2418, (true, 11532, 1, 1210860), (true, 12005773, 69, 11806322255)),
   (2465, (true, 21025, 1, 3027600), (true, 3690241, 33, 4864325464)),
   (2530, (true, 2645, 1, 39675), (true, 209484, 5, 91404852)),
   (2569, (true, 3703, 1, 162288), (true, 60333605641, 3983, 10927439660092920)),
   (2594, (true, 1682209, 6, 2178460655), (false, 5014210082, 2281, 887296243658832))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert9

#print axioms Rank2Cert9.on_curve
#print axioms Rank2Cert9.indep
#print axioms Rank2Cert9.count
