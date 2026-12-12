/-
  bsd/Rank2Cert551.lean — T39 cycle 1276 (goal G782): rank ≥ 2 for 3 of the 7 congruent curves in 110801–111000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert551
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (110810, (false, 5140890, 7, 3961568400), (false, 36825716835, 1361, 38749491855644025)),
   (110890, (false, 43264, 1, 21237216), (true, 263482023025, 1448, 63626832813609975)),
   (110905, (false, 107584, 1, 8835336), (true, 8713361, 8, 14918389191))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert551

#print axioms Rank2Cert551.on_curve
#print axioms Rank2Cert551.indep
#print axioms Rank2Cert551.count
