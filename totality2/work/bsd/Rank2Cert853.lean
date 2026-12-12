/-
  bsd/Rank2Cert853.lean — T39 cycle 2046 (goal G871): rank ≥ 2 for 2 of the 12 congruent curves in 171201–171400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert853
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (171210, (true, 204490, 1, 50564800), (true, 120257904, 7, 1315561340808)),
   (171395, (false, 109409895, 26, 398811643125), (false, 335968479, 4538, 64695845968734519))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert853

#print axioms Rank2Cert853.on_curve
#print axioms Rank2Cert853.indep
#print axioms Rank2Cert853.count
