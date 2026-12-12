/-
  bsd/Rank2Cert715.lean — T39 cycle 1622 (goal G843): rank ≥ 2 for 3 of the 10 congruent curves in 143601–143800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert715
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (143715, (true, 59530185, 8, 453794494725), (false, 27885, 41, 40341787200)),
   (143786, (true, 209083833, 38, 356274618483), (true, 829470701084089, 34268, 23389016111435335234515)),
   (143787, (true, 20790525, 1, 94795516620), (false, 103664687, 32, 1064578552345))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert715

#print axioms Rank2Cert715.on_curve
#print axioms Rank2Cert715.indep
#print axioms Rank2Cert715.count
