/-
  bsd/Rank2Cert324.lean — T39 cycle 711 (goal G424): rank ≥ 2 for 3 of the 8 congruent curves in 65401–65600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert324
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (65481, (false, 933156, 5, 1299286422), (false, 158447, 4, 412242823)),
   (65490, (true, 5795865, 2, 13939055325), (false, 15891060, 91, 2160964768500)),
   (65586, (false, 596594192, 281, 125649913891528), (true, 1096699217577, 2984, 972124082165228139))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert324

#print axioms Rank2Cert324.on_curve
#print axioms Rank2Cert324.indep
#print axioms Rank2Cert324.count
