/-
  bsd/Rank2Cert760.lean — T39 cycle 1712 (goal G848): rank ≥ 2 for 3 of the 7 congruent curves in 152601–152800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert760
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (152609, (true, 485537, 1, 321178416), (false, 758063, 7, 6477176784)),
   (152691, (true, 201243, 1, 58806468), (false, 4269419, 15, 70436970604)),
   (152698, (false, 17219475, 19, 217297621905), (true, 185800286, 25, 2172985703784))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert760

#print axioms Rank2Cert760.on_curve
#print axioms Rank2Cert760.indep
#print axioms Rank2Cert760.count
