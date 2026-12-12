/-
  bsd/Rank2Cert68.lean — T39 cycle 415 (goal G131): rank ≥ 2 for 5 of the 9 congruent curves in 14201–14400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert68
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (14209, (true, 356794321, 138, 4392652533425), (true, 223983546361, 2898, 89706990617197435)),
   (14289, (true, 10018833, 17, 28893077928), (false, 1306833, 17, 4478116104)),
   (14322, (true, 380556, 5, 79536204), (true, 61047525, 47, 407931771555)),
   (14385, (true, 18769, 1, 1651672), (true, 14415, 1, 111600)),
   (14393, (false, 603729, 65, 47247371556), (true, 16466560525801, 17885, 64154811005190143076))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert68

#print axioms Rank2Cert68.on_curve
#print axioms Rank2Cert68.indep
#print axioms Rank2Cert68.count
