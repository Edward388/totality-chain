/-
  bsd/Rank2Cert40.lean — T39 cycle 380 (goal G101): rank ≥ 2 for 6 of the 7 congruent curves in 8601–8800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert40
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (8601, (true, 15228, 1, 1550718), (true, 4461072015625, 9542, 9276025979487003875)),
   (8690, (true, 21403690, 9, 98968731400), (true, 9900, 1, 471900)),
   (8705, (false, 108900, 29, 2415631350), (true, 3029288035225, 17798, 2182856689982716725)),
   (8729, (true, 12943, 1, 1087212), (true, 698188922929, 999, 583345191485294020)),
   (8762, (false, 234650, 7, 174164640), (true, 1993394345028025, 231546, 86493345622602539427955)),
   (8786, (true, 22898, 1, 3199728), (true, 119232, 1, 41058864))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert40

#print axioms Rank2Cert40.on_curve
#print axioms Rank2Cert40.indep
#print axioms Rank2Cert40.count
