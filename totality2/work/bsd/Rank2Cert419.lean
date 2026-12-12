/-
  bsd/Rank2Cert419.lean — T39 cycle 986 (goal G649): rank ≥ 2 for 2 of the 7 congruent curves in 84401–84600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert419
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (84545, (false, 18496, 1, 11219592), (true, 1379604318407823277225, 5142483, 51242610624845348371142216243600)),
   (84570, (false, 54150, 1, 15116400), (false, 98609070, 121, 12256426438200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert419

#print axioms Rank2Cert419.on_curve
#print axioms Rank2Cert419.indep
#print axioms Rank2Cert419.count
