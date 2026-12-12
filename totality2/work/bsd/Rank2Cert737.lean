/-
  bsd/Rank2Cert737.lean — T39 cycle 1666 (goal G846): rank ≥ 2 for 3 of the 6 congruent curves in 148001–148200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert737
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (148155, (true, 151725, 1, 12744900), (true, 2357475, 1, 3612528900)),
   (148161, (true, 58227273, 19, 175613455368), (false, 633737, 7, 5757361532)),
   (148170, (false, 772475, 3, 955376675), (true, 28829680, 13, 76710442600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert737

#print axioms Rank2Cert737.on_curve
#print axioms Rank2Cert737.indep
#print axioms Rank2Cert737.count
