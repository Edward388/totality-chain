/-
  bsd/Rank2Cert668.lean — T39 cycle 1528 (goal G839): rank ≥ 2 for 3 of the 5 congruent curves in 134201–134400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert668
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (134249, (true, 3433609, 4, 4963770075), (false, 799236, 5, 2914147662)),
   (134274, (true, 347778, 1, 189191232), (false, 234537086, 65, 7910853739712)),
   (134386, (false, 2494863, 8, 13000823031), (false, 142100, 11, 6129426660))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert668

#print axioms Rank2Cert668.on_curve
#print axioms Rank2Cert668.indep
#print axioms Rank2Cert668.count
