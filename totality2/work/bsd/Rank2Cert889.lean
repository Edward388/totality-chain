/-
  bsd/Rank2Cert889.lean — T39 cycle 2124 (goal G875): rank ≥ 2 for 2 of the 9 congruent curves in 178401–178600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert889
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (178451, (true, 653013, 1, 507608772), (true, 48344445402289, 3794, 335664928734341468865)),
   (178562, (true, 22941702, 11, 36947064840), (false, 897925687, 82, 23883990860955))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert889

#print axioms Rank2Cert889.on_curve
#print axioms Rank2Cert889.indep
#print axioms Rank2Cert889.count
