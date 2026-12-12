/-
  bsd/Rank2Cert580.lean — T39 cycle 1344 (goal G797): rank ≥ 2 for 2 of the 5 congruent curves in 116601–116800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert580
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (116705, (true, 210135144025, 1001, 80033574356735700), (true, 121282490685889, 23253, 1140639306245713261988)),
   (116729, (false, 1737488, 13, 25902120804), (true, 24685962439009, 6748, 119775220331274597615))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert580

#print axioms Rank2Cert580.on_curve
#print axioms Rank2Cert580.indep
#print axioms Rank2Cert580.count
