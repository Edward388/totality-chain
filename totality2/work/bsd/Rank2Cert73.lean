/-
  bsd/Rank2Cert73.lean — T39 cycle 421 (goal G136): rank ≥ 2 for 3 of the 9 congruent curves in 15201–15400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert73
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (15249, (true, 142129, 2, 48397375), (true, 80937, 2, 15135219)),
   (15281, (true, 1159543, 1, 1248511572), (true, 16343488, 9, 65882193832)),
   (15378, (false, 1776192, 17, 5429405520), (false, 50762514, 65, 288930273984))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert73

#print axioms Rank2Cert73.on_curve
#print axioms Rank2Cert73.indep
#print axioms Rank2Cert73.count
