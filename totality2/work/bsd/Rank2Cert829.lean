/-
  bsd/Rank2Cert829.lean — T39 cycle 1996 (goal G869): rank ≥ 2 for 3 of the 13 congruent curves in 166401–166600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert829
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (166515, (true, 525809244435, 961, 364607729259705000), (true, 1305015625, 14, 47128944311875)),
   (166530, (false, 62846, 1, 38660608), (true, 505141, 1, 338949611)),
   (166579, (false, 262401251, 41, 1583543188080), (true, 940914704994889, 69222, 15282055900675189225405))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert829

#print axioms Rank2Cert829.on_curve
#print axioms Rank2Cert829.indep
#print axioms Rank2Cert829.count
