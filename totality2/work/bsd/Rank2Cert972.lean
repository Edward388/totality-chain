/-
  bsd/Rank2Cert972.lean — T39 cycle 2300 (goal G883): rank ≥ 2 for 2 of the 10 congruent curves in 195001–195200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert972
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (195130, (false, 44793711, 20, 427797726663), (true, 1108080, 1, 1148196600)),
   (195177, (true, 198025, 1, 14891480), (false, 44109824, 405, 212620891599424))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert972

#print axioms Rank2Cert972.on_curve
#print axioms Rank2Cert972.indep
#print axioms Rank2Cert972.count
