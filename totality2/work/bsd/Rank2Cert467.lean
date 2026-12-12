/-
  bsd/Rank2Cert467.lean — T39 cycle 1092 (goal G721): rank ≥ 2 for 3 of the 10 congruent curves in 94001–94200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert467
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (94089, (true, 182521600, 43, 745918827920), (true, 21587874249, 5, 3171865891774932)),
   (94170, (true, 222066, 1, 94770936), (true, 3049356, 5, 3384320004)),
   (94177, (true, 186477186592225, 36576, 1877352186649717776815), (true, 407077438266702025, 1117732, 248640960824053215627658245))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert467

#print axioms Rank2Cert467.on_curve
#print axioms Rank2Cert467.indep
#print axioms Rank2Cert467.count
