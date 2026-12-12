/-
  bsd/Rank2Cert1109.lean — T39 cycle 2574 (goal G897): rank ≥ 2 for 2 of the 9 congruent curves in 222401–222600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1109
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (222555, (true, 71395644, 11, 558706612122), (true, 29067679188025, 7498, 141455197038400019675)),
   (222585, (false, 263099375, 37, 2493520568000), (false, 109855625, 117, 31915107680500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1109

#print axioms Rank2Cert1109.on_curve
#print axioms Rank2Cert1109.indep
#print axioms Rank2Cert1109.count
