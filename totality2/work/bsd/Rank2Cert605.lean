/-
  bsd/Rank2Cert605.lean — T39 cycle 1394 (goal G815): rank ≥ 2 for 2 of the 8 congruent curves in 121601–121800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert605
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (121730, (true, 211688470, 23, 2934002194200), (true, 150790241, 16, 1811680598511)),
   (121737, (false, 6201872, 13, 48852114940), (true, 467313, 1, 308426580))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert605

#print axioms Rank2Cert605.on_curve
#print axioms Rank2Cert605.indep
#print axioms Rank2Cert605.count
