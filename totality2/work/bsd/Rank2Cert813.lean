/-
  bsd/Rank2Cert813.lean — T39 cycle 1948 (goal G858): rank ≥ 2 for 2 of the 7 congruent curves in 163201–163400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert813
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (163306, (false, 28141542, 107, 9917322647232), (false, 2581150, 7, 12168790920)),
   (163385, (true, 230625, 1, 78166500), (true, 7591286842441, 4845, 18050026989935733364))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert813

#print axioms Rank2Cert813.on_curve
#print axioms Rank2Cert813.indep
#print axioms Rank2Cert813.count
