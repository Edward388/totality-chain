/-
  bsd/Rank2Cert935.lean — T39 cycle 2220 (goal G879): rank ≥ 2 for 2 of the 7 congruent curves in 187601–187800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert935
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (187635, (false, 11854815, 16, 160271031375), (false, 6283389, 11, 54688090716)),
   (187746, (false, 341172, 7, 5369756652), (true, 250821, 1, 83296845))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert935

#print axioms Rank2Cert935.on_curve
#print axioms Rank2Cert935.indep
#print axioms Rank2Cert935.count
