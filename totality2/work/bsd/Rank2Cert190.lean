/-
  bsd/Rank2Cert190.lean — T39 cycle 550 (goal G264): rank ≥ 2 for 2 of the 7 congruent curves in 38601–38800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert190
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (38690, (true, 1755625, 6, 1416087125), (true, 15803186, 11, 60002919984)),
   (38731, (true, 135531, 1, 47814360), (false, 915359903, 2808, 9239466782685329))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert190

#print axioms Rank2Cert190.on_curve
#print axioms Rank2Cert190.indep
#print axioms Rank2Cert190.count
