/-
  bsd/Rank2Cert1161.lean — T39 cycle 2678 (goal G902): rank ≥ 2 for 3 of the 11 congruent curves in 232801–233000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1161
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (232810, (false, 7781031, 10, 61206692547), (false, 26613190, 11, 47642151600)),
   (232841, (false, 3814209, 5, 8587903464), (true, 3469312, 3, 5149942336)),
   (232914, (false, 156816, 5, 2305012248), (true, 110000946, 17, 912484686960))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1161

#print axioms Rank2Cert1161.on_curve
#print axioms Rank2Cert1161.indep
#print axioms Rank2Cert1161.count
