/-
  bsd/Rank2Cert484.lean — T39 cycle 1128 (goal G748): rank ≥ 2 for 5 of the 12 congruent curves in 97401–97600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert484
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (97435, (true, 47073065, 2, 322956350925), (true, 66285046570380625, 45208, 17065593193797694948481625)),
   (97545, (true, 100905, 1, 8202600), (true, 63608041966225, 11426, 497032545422065411025)),
   (97546, (true, 485809, 2, 201729225), (true, 98838, 1, 5007792)),
   (97554, (true, 453409053, 23, 9591882811497), (false, 302759975, 58, 2203216006915)),
   (97585, (false, 3364, 1, 5656566), (false, 69696, 1, 18031992))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert484

#print axioms Rank2Cert484.on_curve
#print axioms Rank2Cert484.indep
#print axioms Rank2Cert484.count
