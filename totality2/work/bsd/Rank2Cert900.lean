/-
  bsd/Rank2Cert900.lean — T39 cycle 2148 (goal G876): rank ≥ 2 for 4 of the 6 congruent curves in 180601–180800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert900
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (180635, (false, 176400, 1, 16331700), (true, 78011283025, 652, 3842467567496025)),
   (180642, (true, 629442, 1, 478375920), (true, 855393, 2, 423419535)),
   (180705, (true, 310993305, 41, 1175554692900), (true, 156326634394225, 8074, 1949004734736905877025)),
   (180785, (true, 256025, 1, 91730100), (false, 148878224, 29, 376372793676))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert900

#print axioms Rank2Cert900.on_curve
#print axioms Rank2Cert900.indep
#print axioms Rank2Cert900.count
