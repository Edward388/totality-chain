/-
  bsd/Rank2Cert843.lean — T39 cycle 2024 (goal G870): rank ≥ 2 for 4 of the 9 congruent curves in 169201–169400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert843
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (169210, (false, 90000, 1, 42987000), (true, 205299610, 31, 1795651611600)),
   (169323, (true, 1383123, 1, 1614403980), (false, 161058975, 38, 2334623524695)),
   (169330, (true, 411845, 1, 240929325), (true, 174951756, 31, 849857313396)),
   (169395, (true, 1166445, 1, 1246429800), (false, 62929725, 137, 25216485100200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert843

#print axioms Rank2Cert843.on_curve
#print axioms Rank2Cert843.indep
#print axioms Rank2Cert843.count
