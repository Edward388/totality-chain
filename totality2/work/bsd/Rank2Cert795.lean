/-
  bsd/Rank2Cert795.lean — T39 cycle 1904 (goal G856): rank ≥ 2 for 2 of the 6 congruent curves in 159601–159800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert795
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (159666, (true, 9287616, 7, 15253196400), (true, 14735916, 1, 56564012700)),
   (159681, (false, 173417, 23, 35176597948), (false, 6284288, 7, 11685375136))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert795

#print axioms Rank2Cert795.on_curve
#print axioms Rank2Cert795.indep
#print axioms Rank2Cert795.count
