/-
  bsd/Rank2Cert214.lean — T39 cycle 578 (goal G292): rank ≥ 2 for 6 of the 11 congruent curves in 43401–43600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert214
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (43401, (true, 395641, 3, 39564100), (true, 197530716, 55, 2074266643014)),
   (43435, (true, 186515, 1, 78336300), (true, 452965, 3, 154008100)),
   (43491, (true, 53067, 1, 7004844), (true, 6041653744, 279, 388957087276660)),
   (43530, (false, 126150, 11, 1870221600), (false, 20319870, 23, 48834351000)),
   (43554, (false, 18910122, 223, 9418210329528), (true, 379542, 1, 232279704)),
   (43555, (false, 23951871, 28, 119111292033), (true, 81995, 1, 19892700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert214

#print axioms Rank2Cert214.on_curve
#print axioms Rank2Cert214.indep
#print axioms Rank2Cert214.count
