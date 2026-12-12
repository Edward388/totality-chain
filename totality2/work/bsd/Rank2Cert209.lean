/-
  bsd/Rank2Cert209.lean — T39 cycle 571 (goal G285): rank ≥ 2 for 2 of the 9 congruent curves in 42401–42600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert209
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (42490, (false, 13690, 1, 4706400), (false, 739634315, 141, 11098356093125)),
   (42594, (true, 565068, 1, 423558828), (false, 4965518, 11, 3076445456))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert209

#print axioms Rank2Cert209.on_curve
#print axioms Rank2Cert209.indep
#print axioms Rank2Cert209.count
