/-
  bsd/Rank2Cert868.lean — T39 cycle 2076 (goal G873): rank ≥ 2 for 6 of the 14 congruent curves in 174201–174400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert868
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (174202, (false, 136367, 2, 252340935), (false, 38624607, 172, 32028003684495)),
   (174233, (false, 3579664, 5, 4695522084), (true, 408565369, 15, 8220228014528)),
   (174234, (true, 263538, 1, 101503512), (true, 26541717, 11, 83071138059)),
   (174265, (true, 309465, 1, 142264200), (true, 116407204225, 764, 19312788083455425)),
   (174369, (false, 752043503, 124, 70573155670009), (true, 14207924809, 206, 1445738189379965)),
   (174370, (true, 179564, 1, 18168612), (false, 15933543170, 1799, 71206083692858400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert868

#print axioms Rank2Cert868.on_curve
#print axioms Rank2Cert868.indep
#print axioms Rank2Cert868.count
