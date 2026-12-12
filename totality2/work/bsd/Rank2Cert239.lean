/-
  bsd/Rank2Cert239.lean — T39 cycle 606 (goal G319): rank ≥ 2 for 4 of the 9 congruent curves in 48401–48600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert239
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (48410, (true, 90846, 1, 23170056), (false, 14911907915, 1107, 7011712909749275)),
   (48490, (true, 1391290, 3, 1558244800), (true, 1151139922973209, 23034, 39046641442102660673827)),
   (48505, (true, 26435225, 16, 119989486275), (true, 51304515025, 462, 11381660013604175)),
   (48570, (true, 75645, 1, 15950025), (false, 50000430, 47, 671245896600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert239

#print axioms Rank2Cert239.on_curve
#print axioms Rank2Cert239.indep
#print axioms Rank2Cert239.count
