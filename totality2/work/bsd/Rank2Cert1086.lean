/-
  bsd/Rank2Cert1086.lean — T39 cycle 2528 (goal G894): rank ≥ 2 for 2 of the 7 congruent curves in 217801–218000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1086
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (217833, (true, 347967, 1, 160064820), (false, 258165897, 47, 6524632160640)),
   (217930, (true, 218880, 1, 9530400), (false, 35860955, 53, 3659596665075))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1086

#print axioms Rank2Cert1086.on_curve
#print axioms Rank2Cert1086.indep
#print axioms Rank2Cert1086.count
