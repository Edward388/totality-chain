/-
  bsd/Rank2Cert319.lean — T39 cycle 698 (goal G411): rank ≥ 2 for 4 of the 7 congruent curves in 64401–64600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert319
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (64491, (true, 2301289, 2, 3469052845), (true, 78652, 1, 12626614)),
   (64505, (false, 1432809, 5, 885794364), (false, 132951455, 66, 2854243530775)),
   (64554, (true, 247254, 1, 118681920), (false, 6198055479, 1424, 10293983973847035)),
   (64586, (true, 65478508, 1, 529843915188), (true, 22840225333, 579, 1098914368654277))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert319

#print axioms Rank2Cert319.on_curve
#print axioms Rank2Cert319.indep
#print axioms Rank2Cert319.count
