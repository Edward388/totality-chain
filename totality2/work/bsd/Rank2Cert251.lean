/-
  bsd/Rank2Cert251.lean — T39 cycle 619 (goal G332): rank ≥ 2 for 2 of the 9 congruent curves in 50801–51000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert251
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (50915, (true, 112608085, 23, 1160278095900), (true, 19382780435, 581, 1247588212903500)),
   (50955, (false, 11265005, 107, 1957668142600), (true, 545025, 2, 373174425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert251

#print axioms Rank2Cert251.on_curve
#print axioms Rank2Cert251.indep
#print axioms Rank2Cert251.count
