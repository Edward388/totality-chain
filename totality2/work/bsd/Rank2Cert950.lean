/-
  bsd/Rank2Cert950.lean — T39 cycle 2256 (goal G881): rank ≥ 2 for 4 of the 11 congruent curves in 190601–190800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert950
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (190641, (true, 111143703, 17, 1017631744668), (true, 15713649027894831841, 931385, 62286154666319661127313662736)),
   (190762, (true, 9787558, 3, 30145678640), (true, 28759891980625, 11222, 84795939979057248825)),
   (190785, (false, 2064615, 4, 3230732925), (true, 5056711, 5, 3776903416)),
   (190795, (true, 194379583225, 622, 79279275146617275), (true, 241634247178921, 23154, 3402971002557756525581))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert950

#print axioms Rank2Cert950.on_curve
#print axioms Rank2Cert950.indep
#print axioms Rank2Cert950.count
