/-
  bsd/Rank2Cert383.lean — T39 cycle 894 (goal G599): rank ≥ 2 for 3 of the 7 congruent curves in 77201–77400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert383
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (77226, (false, 1350723, 31, 86237892279), (true, 2715781, 5, 3147590179)),
   (77330, (true, 31864844, 19, 86729178228), (true, 223850, 1, 99389400)),
   (77361, (true, 961633235641, 1160, 937464041011078061), (true, 1057755025, 116, 6104305259065))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert383

#print axioms Rank2Cert383.on_curve
#print axioms Rank2Cert383.indep
#print axioms Rank2Cert383.count
