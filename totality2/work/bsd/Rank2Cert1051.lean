/-
  bsd/Rank2Cert1051.lean — T39 cycle 2458 (goal G891): rank ≥ 2 for 1 of the 5 congruent curves in 210801–211000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1051
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (210865, (false, 112896, 1, 59840592), (true, 108530911045489, 18150, 868733285889758328737))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1051

#print axioms Rank2Cert1051.on_curve
#print axioms Rank2Cert1051.indep
#print axioms Rank2Cert1051.count
