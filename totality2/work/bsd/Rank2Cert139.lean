/-
  bsd/Rank2Cert139.lean — T39 cycle 491 (goal G208): rank ≥ 2 for 2 of the 3 congruent curves in 28401–28600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert139
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (28441, (true, 30880249, 31, 79866759960), (false, 1002861671, 191, 8425779139680)),
   (28545, (true, 29929, 1, 1556308), (false, 31152975, 1642, 429562222423425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert139

#print axioms Rank2Cert139.on_curve
#print axioms Rank2Cert139.indep
#print axioms Rank2Cert139.count
