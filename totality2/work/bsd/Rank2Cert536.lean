/-
  bsd/Rank2Cert536.lean — T39 cycle 1242 (goal G780): rank ≥ 2 for 4 of the 6 congruent curves in 107801–108000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert536
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (107835, (true, 1965915, 1, 2752281000), (true, 24339900, 1, 120080896650)),
   (107931, (true, 201243, 1, 76195728), (false, 51483, 1, 21523824)),
   (107954, (false, 26918647, 22, 232342913733), (true, 108403834, 27, 776210213240)),
   (107970, (true, 9555345, 8, 20400661575), (true, 63617445, 11, 496601574525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert536

#print axioms Rank2Cert536.on_curve
#print axioms Rank2Cert536.indep
#print axioms Rank2Cert536.count
