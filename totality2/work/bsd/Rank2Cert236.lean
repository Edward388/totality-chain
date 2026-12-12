/-
  bsd/Rank2Cert236.lean — T39 cycle 602 (goal G315): rank ≥ 2 for 3 of the 5 congruent curves in 47801–48000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert236
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (47859, (true, 207088, 1, 91688212), (true, 14615227, 17, 18053791316)),
   (47905, (true, 48841, 1, 2103036), (true, 4220095, 3, 8623924100)),
   (47994, (true, 8009868, 11, 15613095492), (true, 12216582, 1, 42699345696))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert236

#print axioms Rank2Cert236.on_curve
#print axioms Rank2Cert236.indep
#print axioms Rank2Cert236.count
