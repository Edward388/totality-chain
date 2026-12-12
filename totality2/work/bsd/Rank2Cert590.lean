/-
  bsd/Rank2Cert590.lean — T39 cycle 1364 (goal G806): rank ≥ 2 for 2 of the 6 congruent curves in 118601–118800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert590
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (118626, (false, 2154512, 11, 20830100408), (true, 110772850, 11, 1156040436880)),
   (118657, (false, 4903983, 16, 66385487385), (true, 3182832, 1, 5674381980))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert590

#print axioms Rank2Cert590.on_curve
#print axioms Rank2Cert590.indep
#print axioms Rank2Cert590.count
