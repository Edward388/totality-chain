/-
  bsd/Rank2Cert102.lean — T39 cycle 453 (goal G170): rank ≥ 2 for 6 of the 10 congruent curves in 21001–21200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert102
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (21009, (true, 34263, 1, 5010012), (true, 906185611908889, 84623, 26900257023329079073060)),
   (21034, (true, 12703626, 17, 39758169360), (true, 86029056784225, 44398, 699149242537764378255)),
   (21041, (true, 59740424431249, 30805, 435191633204466088932), (true, 3506814277201, 6560, 6344348675930944551)),
   (21049, (true, 14292271, 11, 53167248120), (true, 11377129, 23, 7876224840)),
   (21090, (true, 4942090, 13, 7610818600), (true, 53946, 1, 11532456)),
   (21170, (false, 3069504, 97, 348936866256), (true, 772705, 6, 112042225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert102

#print axioms Rank2Cert102.on_curve
#print axioms Rank2Cert102.indep
#print axioms Rank2Cert102.count
