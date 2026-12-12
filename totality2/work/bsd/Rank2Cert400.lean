/-
  bsd/Rank2Cert400.lean — T39 cycle 935 (goal G623): rank ≥ 2 for 3 of the 8 congruent curves in 80601–80800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert400
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (80619, (true, 84408093, 19, 727935394032), (true, 112544124, 23, 1104901937370)),
   (80674, (true, 381467009, 46, 6662866265055), (false, 137241522, 509, 244851379794912)),
   (80699, (false, 25385828, 21, 125666683246), (true, 82908, 1, 5473902))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert400

#print axioms Rank2Cert400.on_curve
#print axioms Rank2Cert400.indep
#print axioms Rank2Cert400.count
