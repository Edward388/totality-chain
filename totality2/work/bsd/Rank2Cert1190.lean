/-
  bsd/Rank2Cert1190.lean — T39 cycle 2748 (goal G905): rank ≥ 2 for 2 of the 13 congruent curves in 238601–238800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1190
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (238602, (false, 192027, 1, 62059635), (false, 597051, 5, 4585992957)),
   (238641, (true, 151059753, 11, 1822384860192), (true, 4179493201, 106, 207264501022735))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1190

#print axioms Rank2Cert1190.on_curve
#print axioms Rank2Cert1190.indep
#print axioms Rank2Cert1190.count
