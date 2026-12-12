/-
  bsd/Rank2Cert265.lean — T39 cycle 633 (goal G346): rank ≥ 2 for 5 of the 10 congruent curves in 53601–53800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert265
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (53601, (false, 6346457, 11, 3367714688), (false, 14263952, 31, 186935646772)),
   (53618, (true, 367353, 2, 180765165), (true, 12193260853225, 3232, 42532523339929680885)),
   (53634, (true, 34245309, 25, 40991634873), (false, 92740703699, 1483, 22197421351524545)),
   (53690, (false, 4747210, 11, 9662811600), (true, 8236046, 11, 14528385144)),
   (53737, (false, 1245456, 5, 562036572), (true, 110019121, 45, 170094910456))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert265

#print axioms Rank2Cert265.on_curve
#print axioms Rank2Cert265.indep
#print axioms Rank2Cert265.count
