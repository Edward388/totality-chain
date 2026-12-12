/-
  bsd/Rank2Cert841.lean — T39 cycle 2020 (goal G870): rank ≥ 2 for 4 of the 9 congruent curves in 168801–169000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert841
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (168810, (true, 26294640, 7, 127989160200), (false, 87584850, 23, 163032240600)),
   (168889, (true, 297689, 1, 133752360), (true, 6664599769, 127, 496556043466680)),
   (168929, (true, 3396753, 4, 3791650233), (true, 69449238971641, 17936, 360362845006880139405)),
   (168961, (false, 136161, 1, 36914760), (true, 1148797880754241, 30063, 38591737893866276742520))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert841

#print axioms Rank2Cert841.on_curve
#print axioms Rank2Cert841.indep
#print axioms Rank2Cert841.count
