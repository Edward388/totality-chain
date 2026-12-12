/-
  bsd/Rank2Cert57.lean — T39 cycle 398 (goal G118): rank ≥ 2 for 4 of the 5 congruent curves in 12001–12200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert57
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (12035, (true, 2036525, 13, 147090900), (true, 110314986769, 2410, 28345356010870353)),
   (12121, (true, 139129, 1, 51697800), (true, 8642273, 13, 24682331688)),
   (12155, (true, 48841, 2, 1025661), (true, 63580, 1, 15736050)),
   (12185, (true, 50760851362225, 5031, 361647385661337262300), (true, 1057665198715225, 290524, 8026697617979489816925))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert57

#print axioms Rank2Cert57.on_curve
#print axioms Rank2Cert57.indep
#print axioms Rank2Cert57.count
