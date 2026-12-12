/-
  bsd/Rank2Cert667.lean — T39 cycle 1526 (goal G839): rank ≥ 2 for 5 of the 8 congruent curves in 134001–134200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert667
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (134090, (true, 15634894, 7, 56097999672), (false, 2915, 117, 99103135175)),
   (134106, (false, 7098, 1, 11282544), (true, 101029434, 17, 937788928560)),
   (134130, (false, 20816670, 13, 40936618800), (true, 1346434, 3, 691972352)),
   (134139, (true, 1187836225, 38, 40390810876295), (true, 462549027344209, 58588, 949046338251086523175)),
   (134178, (true, 6301977, 4, 14874035715), (true, 834537, 2, 583796565))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert667

#print axioms Rank2Cert667.on_curve
#print axioms Rank2Cert667.indep
#print axioms Rank2Cert667.count
