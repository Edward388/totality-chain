/-
  bsd/Rank2Cert146.lean — T39 cycle 500 (goal G216): rank ≥ 2 for 6 of the 9 congruent curves in 29801–30000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert146
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (29859, (true, 2677357, 3, 4358737196), (false, 125131077, 883, 260419190084712)),
   (29865, (true, 31740, 1, 1914750), (false, 10761135, 32, 93904878375)),
   (29866, (false, 760384, 149, 578183637360), (true, 1397537, 4, 1552552911)),
   (29915, (true, 931225, 2, 891182325), (true, 6731836, 15, 295117334)),
   (29954, (false, 15842, 1, 3199728), (true, 2733982145125753729, 9468018, 850344775338822938760992545)),
   (29986, (true, 128122, 1, 44586456), (false, 55011150, 43, 51291389520))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert146

#print axioms Rank2Cert146.on_curve
#print axioms Rank2Cert146.indep
#print axioms Rank2Cert146.count
