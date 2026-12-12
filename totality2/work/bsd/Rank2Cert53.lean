/-
  bsd/Rank2Cert53.lean — T39 cycle 394 (goal G114): rank ≥ 2 for 8 of the 9 congruent curves in 11201–11400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert53
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (11201, (false, 8303, 71, 5145066696), (true, 64144081, 41, 491098424880)),
   (11211, (true, 377437, 3, 223442704), (true, 380899588189201, 184254, 290695465453362839855)),
   (11226, (false, 7078039775, 1888, 3313469794707505), (false, 7001282, 2313, 158915070830872)),
   (11234, (false, 10082, 1, 497568), (true, 85792665079489, 54636, 731428285635123394015)),
   (11265, (true, 33840060, 11, 196695348750), (true, 1125267025, 237, 31214180017900)),
   (11297, (true, 238975, 3, 105722540), (true, 3068384449, 85, 169906875559668)),
   (11330, (true, 53045, 1, 11935125), (true, 4201164, 1, 8610985812)),
   (11369, (true, 46824199321, 553, 10104272488227240), (true, 599145901186849, 228123, 2313510525595954854280))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert53

#print axioms Rank2Cert53.on_curve
#print axioms Rank2Cert53.indep
#print axioms Rank2Cert53.count
