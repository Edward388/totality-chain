/-
  bsd/Rank2Cert647.lean — T39 cycle 1486 (goal G836): rank ≥ 2 for 3 of the 10 congruent curves in 130001–130200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert647
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (130011, (true, 222789, 1, 85395240), (true, 4487163, 1, 9501133032)),
   (130065, (true, 142129, 1, 21603608), (true, 111716865, 29, 240014864700)),
   (130074, (true, 409374, 1, 248353560), (false, 38481954, 65, 3400779166344))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert647

#print axioms Rank2Cert647.on_curve
#print axioms Rank2Cert647.indep
#print axioms Rank2Cert647.count
