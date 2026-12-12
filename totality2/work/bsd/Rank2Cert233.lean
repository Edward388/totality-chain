/-
  bsd/Rank2Cert233.lean — T39 cycle 599 (goal G312): rank ≥ 2 for 8 of the 14 congruent curves in 47201–47400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert233
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (47235, (false, 19459815, 46, 432471494475), (false, 15448101, 19, 28375594632)),
   (47242, (false, 4839686150, 387, 359057343310640), (false, 522193239, 110, 5313808949259)),
   (47249, (true, 130479560245225, 52089, 277441595587665931420), (true, 1339494486801025, 20419, 49018997290968115877460)),
   (47299, (false, 15876, 1, 5613930), (true, 58667, 1, 8406636)),
   (47321, (true, 1119638521, 1, 37464224517720), (false, 350050975, 104, 6986195464815)),
   (47355, (true, 1166445, 1, 1258746300), (true, 63525, 1, 10672200)),
   (47362, (false, 98192, 79, 92623725480), (true, 19882818, 17, 64305056640)),
   (47377, (true, 30747673, 24, 78560304515), (true, 1725322369, 25, 71654160149472))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert233

#print axioms Rank2Cert233.on_curve
#print axioms Rank2Cert233.indep
#print axioms Rank2Cert233.count
