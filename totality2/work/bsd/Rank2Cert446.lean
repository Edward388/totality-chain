/-
  bsd/Rank2Cert446.lean — T39 cycle 1046 (goal G692): rank ≥ 2 for 2 of the 4 congruent curves in 89801–90000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert446
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (89835, (true, 674160, 1, 548597700), (true, 6741943069, 241, 350572575621772)),
   (89954, (false, 63504, 1, 16054920), (true, 44171057137, 326, 9063357901314519))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert446

#print axioms Rank2Cert446.on_curve
#print axioms Rank2Cert446.indep
#print axioms Rank2Cert446.count
