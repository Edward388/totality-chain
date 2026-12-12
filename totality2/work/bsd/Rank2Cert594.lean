/-
  bsd/Rank2Cert594.lean — T39 cycle 1372 (goal G806): rank ≥ 2 for 3 of the 5 congruent curves in 119401–119600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert594
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (119474, (true, 868562, 1, 801776304), (false, 1272857582, 273, 314416525581712)),
   (119490, (false, 10115, 1, 11974375), (false, 7307100276, 727, 5362240541651532)),
   (119595, (true, 54772725, 1, 405364289400), (true, 228939, 1, 93407112))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert594

#print axioms Rank2Cert594.on_curve
#print axioms Rank2Cert594.indep
#print axioms Rank2Cert594.count
