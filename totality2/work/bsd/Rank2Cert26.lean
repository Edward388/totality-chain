/-
  bsd/Rank2Cert26.lean — T39 cycle 358 (goal G84): rank ≥ 2 for 4 of the 5 congruent curves in 5801–6000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert26
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (5809, (false, 3600, 1, 273540), (true, 3311275225, 127, 190466673666780)),
   (5865, (true, 180625, 2, 76115375), (true, 7935, 1, 476100)),
   (5962, (true, 1086338, 7, 1090553640), (true, 121977900, 49, 1337858955180)),
   (5986, (false, 4418, 1, 268464), (true, 600281, 10, 34781571))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert26

#print axioms Rank2Cert26.on_curve
#print axioms Rank2Cert26.indep
#print axioms Rank2Cert26.count
