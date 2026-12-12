/-
  bsd/Rank2Cert164.lean — T39 cycle 520 (goal G236): rank ≥ 2 for 4 of the 8 congruent curves in 33401–33600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert164
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (33441, (false, 181476, 17, 4116329370), (false, 86975, 16, 2524608415)),
   (33546, (true, 927522, 1, 892692936), (true, 192246, 1, 82998720)),
   (33553, (true, 17057305057, 88, 2227487271392175), (true, 275820515544025, 2637, 4580782731046665288280)),
   (33586, (true, 319214, 1, 179351760), (true, 9777042, 17, 3669517104))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert164

#print axioms Rank2Cert164.on_curve
#print axioms Rank2Cert164.indep
#print axioms Rank2Cert164.count
