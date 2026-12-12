/-
  bsd/Rank2Cert581.lean — T39 cycle 1346 (goal G797): rank ≥ 2 for 5 of the 8 congruent curves in 116801–117000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert581
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (116857, (true, 7419331584025, 3009, 20002566072308781320), (true, 6091183267037089, 3885, 475392670338892636212688)),
   (116915, (true, 1934960, 1, 2686666500), (true, 228826154915, 59, 109460595767264100)),
   (116961, (true, 61818159, 5, 485498314548), (true, 11921792452415521, 11006, 1301703368374120157202185)),
   (116985, (true, 502681, 2, 130194379), (false, 104757922775, 2617, 257090826404051200)),
   (116994, (true, 139638, 1, 28486152), (true, 657528702, 73, 5356750703184))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert581

#print axioms Rank2Cert581.on_curve
#print axioms Rank2Cert581.indep
#print axioms Rank2Cert581.count
