/-
  bsd/Rank2Cert873.lean — T39 cycle 2086 (goal G873): rank ≥ 2 for 2 of the 5 congruent curves in 175201–175400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert873
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (175234, (false, 73984, 1, 43207200), (true, 4287237529, 100, 256195948313667)),
   (175362, (false, 2938386, 5, 5577195888), (true, 1058802875625, 2182, 670001867091213525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert873

#print axioms Rank2Cert873.on_curve
#print axioms Rank2Cert873.indep
#print axioms Rank2Cert873.count
