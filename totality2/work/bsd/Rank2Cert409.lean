/-
  bsd/Rank2Cert409.lean — T39 cycle 966 (goal G634): rank ≥ 2 for 2 of the 7 congruent curves in 82401–82600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert409
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (82410, (true, 1656441, 4, 1290367539), (false, 204938090, 87, 8433837218800)),
   (82555, (true, 3783025, 2, 7329897825), (true, 13803196, 5, 50706040506))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert409

#print axioms Rank2Cert409.on_curve
#print axioms Rank2Cert409.indep
#print axioms Rank2Cert409.count
