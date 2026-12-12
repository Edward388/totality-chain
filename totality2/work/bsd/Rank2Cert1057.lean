/-
  bsd/Rank2Cert1057.lean — T39 cycle 2470 (goal G892): rank ≥ 2 for 2 of the 7 congruent curves in 212001–212200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1057
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (212065, (true, 574911535, 41, 10814921231400), (true, 3482870400025, 442, 6499429590478891275)),
   (212186, (true, 26588742025, 186, 4167063409659515), (true, 1615471220055625, 84234, 23543042359845794304475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1057

#print axioms Rank2Cert1057.on_curve
#print axioms Rank2Cert1057.indep
#print axioms Rank2Cert1057.count
