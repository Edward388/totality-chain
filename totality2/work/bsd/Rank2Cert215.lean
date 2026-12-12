/-
  bsd/Rank2Cert215.lean — T39 cycle 579 (goal G293): rank ≥ 2 for 3 of the 9 congruent curves in 43601–43800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert215
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (43617, (true, 125692, 1, 41792590), (true, 27275164, 25, 4650415462)),
   (43746, (true, 406836282, 1, 8205962208984), (false, 116334023, 62, 1309669860941)),
   (43795, (true, 212521, 2, 55467981), (true, 1599267683814025, 8458, 63955943332880976263325))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert215

#print axioms Rank2Cert215.on_curve
#print axioms Rank2Cert215.indep
#print axioms Rank2Cert215.count
