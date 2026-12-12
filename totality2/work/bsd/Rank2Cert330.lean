/-
  bsd/Rank2Cert330.lean — T39 cycle 730 (goal G443): rank ≥ 2 for 4 of the 10 congruent curves in 66601–66800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert330
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (66633, (true, 95817, 1, 21313440), (false, 107146101975, 3041, 198629465277818520)),
   (66722, (false, 1922, 1, 2923920), (false, 911186, 5, 1333699488)),
   (66729, (true, 720447, 1, 608880636), (true, 55519140625, 131, 13078914535115000)),
   (66794, (true, 8133853, 9, 17321723783), (true, 11721150, 13, 10805952360))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert330

#print axioms Rank2Cert330.on_curve
#print axioms Rank2Cert330.indep
#print axioms Rank2Cert330.count
