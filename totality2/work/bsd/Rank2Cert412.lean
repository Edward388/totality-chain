/-
  bsd/Rank2Cert412.lean — T39 cycle 972 (goal G639): rank ≥ 2 for 2 of the 5 congruent curves in 83001–83200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert412
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (83129, (true, 71241553, 4, 601207465767), (true, 356929012279225, 3201, 6743285363709288660320)),
   (83139, (false, 16058259, 25, 198032771664), (false, 264729339, 143, 27324231183900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert412

#print axioms Rank2Cert412.on_curve
#print axioms Rank2Cert412.indep
#print axioms Rank2Cert412.count
