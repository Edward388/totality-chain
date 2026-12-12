/-
  bsd/Rank2Cert1095.lean — T39 cycle 2546 (goal G895): rank ≥ 2 for 3 of the 7 congruent curves in 219601–219800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1095
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (219674, (true, 37792377, 8, 215655900621), (false, 91016666, 47, 4547346354720)),
   (219785, (true, 78390438291555625, 165066, 21883848470737945221077875), (true, 3477761469694275625, 1307408, 6447641061069694384194535125)),
   (219786, (true, 445578, 1, 258729408), (false, 92778, 1, 60688656))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1095

#print axioms Rank2Cert1095.on_curve
#print axioms Rank2Cert1095.indep
#print axioms Rank2Cert1095.count
