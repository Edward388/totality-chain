/-
  bsd/Rank2Cert147.lean — T39 cycle 502 (goal G218): rank ≥ 2 for 4 of the 5 congruent curves in 30001–30200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert147
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (30009, (false, 15876, 5, 94507182), (false, 14847257127, 1589, 9053581321629972)),
   (30019, (true, 1858131, 7, 1547628720), (true, 20919861769, 820, 795049083957147)),
   (30081, (false, 161710239, 113, 4430501490240), (true, 208153362205441, 19558, 2998545100983156584665)),
   (30107, (true, 343101276, 95, 3880515237774), (true, 487025, 2, 329326305))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert147

#print axioms Rank2Cert147.on_curve
#print axioms Rank2Cert147.indep
#print axioms Rank2Cert147.count
