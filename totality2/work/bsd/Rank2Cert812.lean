/-
  bsd/Rank2Cert812.lean — T39 cycle 1946 (goal G858): rank ≥ 2 for 2 of the 6 congruent curves in 163001–163200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert812
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (163137, (false, 111519759, 80, 10962679913289), (true, 400163416687225, 48891, 1796895366132927524840)),
   (163139, (true, 2617317, 1, 4226094516), (false, 45227223, 124, 16866715694379))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert812

#print axioms Rank2Cert812.on_curve
#print axioms Rank2Cert812.indep
#print axioms Rank2Cert812.count
