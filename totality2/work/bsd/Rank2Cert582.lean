/-
  bsd/Rank2Cert582.lean — T39 cycle 1348 (goal G797): rank ≥ 2 for 2 of the 4 congruent curves in 117001–117200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert582
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (117059, (false, 283024, 5, 1549586724), (true, 58940124489, 50, 14309063791857987)),
   (117130, (true, 474721, 2, 52694031), (true, 258570, 1, 117218400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert582

#print axioms Rank2Cert582.on_curve
#print axioms Rank2Cert582.indep
#print axioms Rank2Cert582.count
