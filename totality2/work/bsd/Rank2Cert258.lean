/-
  bsd/Rank2Cert258.lean — T39 cycle 626 (goal G339): rank ≥ 2 for 5 of the 7 congruent curves in 52201–52400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert258
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (52210, (false, 1643166, 11, 7819314048), (false, 24652435, 29, 180407105025)),
   (52297, (true, 2302153, 1, 3492120240), (true, 2737850076025, 6103, 3183445610728131720)),
   (52338, (false, 278784, 25, 17270912736), (true, 81862, 1, 18009640)),
   (52346, (false, 51842, 1, 1649928), (false, 24714487, 106, 2921374804677)),
   (52377, (true, 93799225, 6, 908261924635), (false, 248590592, 77, 2934473146480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert258

#print axioms Rank2Cert258.on_curve
#print axioms Rank2Cert258.indep
#print axioms Rank2Cert258.count
