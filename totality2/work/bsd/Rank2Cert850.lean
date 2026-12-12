/-
  bsd/Rank2Cert850.lean — T39 cycle 2040 (goal G871): rank ≥ 2 for 2 of the 6 congruent curves in 170601–170800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert850
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (170601, (false, 81225, 1, 42756840), (true, 303753, 1, 138511368)),
   (170794, (true, 516906, 1, 350762880), (false, 35594, 1, 31515120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert850

#print axioms Rank2Cert850.on_curve
#print axioms Rank2Cert850.indep
#print axioms Rank2Cert850.count
