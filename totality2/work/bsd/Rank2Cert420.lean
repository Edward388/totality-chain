/-
  bsd/Rank2Cert420.lean — T39 cycle 988 (goal G650): rank ≥ 2 for 3 of the 5 congruent curves in 84601–84800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert420
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (84651, (false, 302847, 26, 31490847207), (true, 5728051, 5, 12739185424)),
   (84706, (true, 27040272850, 173, 4426897168883280), (true, 173942839234, 633, 71150938457692960)),
   (84714, (false, 70602, 1, 12439728), (true, 15138103369, 352, 1342105779023045))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert420

#print axioms Rank2Cert420.on_curve
#print axioms Rank2Cert420.indep
#print axioms Rank2Cert420.count
