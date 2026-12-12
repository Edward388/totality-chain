/-
  bsd/Rank2Cert521.lean — T39 cycle 1210 (goal G779): rank ≥ 2 for 2 of the 10 congruent curves in 104801–105000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert521
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (104834, (false, 1150, 1, 3554880), (false, 6106182922, 353, 902408245050312)),
   (104995, (true, 18221405, 11, 55757499300), (true, 145475, 1, 38405400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert521

#print axioms Rank2Cert521.on_curve
#print axioms Rank2Cert521.indep
#print axioms Rank2Cert521.count
