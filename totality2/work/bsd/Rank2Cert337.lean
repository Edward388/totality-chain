/-
  bsd/Rank2Cert337.lean — T39 cycle 752 (goal G465): rank ≥ 2 for 2 of the 6 congruent curves in 68001–68200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert337
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (68034, (true, 107916, 1, 27518580), (true, 68208, 1, 1271592)),
   (68057, (false, 11425364775, 1393, 14063020742460360), (true, 7012661337, 229, 505509767875860))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert337

#print axioms Rank2Cert337.on_curve
#print axioms Rank2Cert337.indep
#print axioms Rank2Cert337.count
