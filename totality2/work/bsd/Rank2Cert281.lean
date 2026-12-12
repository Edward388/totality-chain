/-
  bsd/Rank2Cert281.lean — T39 cycle 651 (goal G363): rank ≥ 2 for 3 of the 7 congruent curves in 56801–57000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert281
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (56865, (true, 25038960, 1, 125291990700), (true, 155002673865, 536, 60685232507432325)),
   (56899, (true, 2459068921, 152, 103055215886835), (false, 100842167987, 3961, 281673989283164808)),
   (56994, (true, 62658, 1, 6516432), (true, 59248, 1, 3939992))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert281

#print axioms Rank2Cert281.on_curve
#print axioms Rank2Cert281.indep
#print axioms Rank2Cert281.count
