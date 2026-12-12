/-
  bsd/Rank2Cert1183.lean — T39 cycle 2734 (goal G904): rank ≥ 2 for 3 of the 7 congruent curves in 237201–237400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1183
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (237291, (true, 34565389, 5, 200202733088), (false, 11610653, 7, 2116700396)),
   (237314, (false, 51842, 9, 4376709008), (false, 560623, 4, 2811853191)),
   (237385, (true, 1415493165025, 2361, 597961822538626100), (true, 6331670070961, 2337, 15594680223273309884))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1183

#print axioms Rank2Cert1183.on_curve
#print axioms Rank2Cert1183.indep
#print axioms Rank2Cert1183.count
