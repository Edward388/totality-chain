/-
  bsd/Rank2Cert314.lean — T39 cycle 692 (goal G405): rank ≥ 2 for 4 of the 8 congruent curves in 63401–63600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert314
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (63427, (true, 65642525, 31, 197401646520), (true, 4189289923, 93, 268815812863780)),
   (63481, (false, 222414775, 142, 18799453832445), (true, 154685485801, 230, 60823580509317549)),
   (63546, (true, 2289169, 6, 125904295), (true, 77658, 1, 12439728)),
   (63570, (true, 67626, 1, 5998824), (false, 6940830, 29, 139657003200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert314

#print axioms Rank2Cert314.on_curve
#print axioms Rank2Cert314.indep
#print axioms Rank2Cert314.count
