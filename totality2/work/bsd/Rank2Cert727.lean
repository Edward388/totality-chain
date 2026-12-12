/-
  bsd/Rank2Cert727.lean — T39 cycle 1646 (goal G845): rank ≥ 2 for 2 of the 6 congruent curves in 146001–146200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert727
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (146010, (true, 246490, 1, 98596000), (false, 576975, 218, 5270770233225)),
   (146049, (false, 2692881, 41, 402854997600), (false, 2278400, 17, 63617669920))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert727

#print axioms Rank2Cert727.on_curve
#print axioms Rank2Cert727.indep
#print axioms Rank2Cert727.count
