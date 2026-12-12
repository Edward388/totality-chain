/-
  bsd/Rank2Cert646.lean — T39 cycle 1484 (goal G835): rank ≥ 2 for 2 of the 10 congruent curves in 129801–130000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert646
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (129890, (true, 46909510, 19, 9196193400), (true, 193430642309, 1033, 59340271851839277)),
   (129955, (true, 2973244, 3, 4713465322), (true, 3224529, 4, 4425649767))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert646

#print axioms Rank2Cert646.on_curve
#print axioms Rank2Cert646.indep
#print axioms Rank2Cert646.count
