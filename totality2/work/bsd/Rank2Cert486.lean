/-
  bsd/Rank2Cert486.lean — T39 cycle 1132 (goal G751): rank ≥ 2 for 2 of the 6 congruent curves in 97801–98000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert486
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (97881, (true, 16716400, 13, 9849920660), (true, 5798697, 7, 7848039816)),
   (97905, (true, 31427505, 17, 76683112200), (true, 282847545, 49, 2645567370900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert486

#print axioms Rank2Cert486.on_curve
#print axioms Rank2Cert486.indep
#print axioms Rank2Cert486.count
