/-
  bsd/Rank2Cert968.lean — T39 cycle 2292 (goal G883): rank ≥ 2 for 2 of the 5 congruent curves in 194201–194400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert968
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (194258, (true, 415150, 1, 236399520), (false, 33450383, 1468, 2421205045380855)),
   (194361, (true, 25149936, 1, 126122437980), (true, 33940324441, 145, 6207305291307136))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert968

#print axioms Rank2Cert968.on_curve
#print axioms Rank2Cert968.indep
#print axioms Rank2Cert968.count
