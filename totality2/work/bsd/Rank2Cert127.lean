/-
  bsd/Rank2Cert127.lean — T39 cycle 479 (goal G196): rank ≥ 2 for 3 of the 7 congruent curves in 26001–26200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert127
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (26115, (false, 21564015, 38, 143658155025), (true, 100180261162081, 60582, 291722950373496879529)),
   (26123, (true, 488153404, 135, 2382740023958), (true, 542268766822225, 125414, 8240748134446087869135)),
   (26130, (true, 516906, 1, 371160504), (true, 134670, 1, 48481200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert127

#print axioms Rank2Cert127.on_curve
#print axioms Rank2Cert127.indep
#print axioms Rank2Cert127.count
