/-
  bsd/Rank2Cert1073.lean — T39 cycle 2502 (goal G893): rank ≥ 2 for 2 of the 10 congruent curves in 215201–215400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1073
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (215209, (true, 122053108321, 741, 10673996238593000), (true, 2365311733849, 1431, 3574049965917279560)),
   (215265, (true, 7625535, 1, 21049043400), (true, 692044469985, 112, 575701946552271825))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1073

#print axioms Rank2Cert1073.on_curve
#print axioms Rank2Cert1073.indep
#print axioms Rank2Cert1073.count
