/-
  bsd/Rank2Cert13.lean — T39 cycle 338 (goal G71): rank ≥ 2 for 6 of the 6 congruent curves in 3201–3400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert13
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (3265, (false, 156816, 17, 368463348), (true, 93412225, 123, 766274254300)),
   (3281, (true, 18769, 1, 2531760), (false, 81, 1, 29520)),
   (3289, (true, 4225, 1, 172380), (true, 3268967, 19, 5506743996)),
   (3290, (true, 1082410, 3, 1125706400), (true, 191646, 1, 83885256)),
   (3355, (true, 21025, 2, 2346825), (true, 1507005, 11, 1781614800)),
   (3379, (true, 77500, 3, 19844650), (true, 27562847925390625, 727302, 4566369587704126371544375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert13

#print axioms Rank2Cert13.on_curve
#print axioms Rank2Cert13.indep
#print axioms Rank2Cert13.count
