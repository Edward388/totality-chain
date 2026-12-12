/-
  bsd/Rank2Cert540.lean — T39 cycle 1252 (goal G781): rank ≥ 2 for 1 of the 5 congruent curves in 108601–108800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert540
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (108721, (true, 5499783, 7, 3204540228), (true, 171039317761, 1197, 29209078597818860))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert540

#print axioms Rank2Cert540.on_curve
#print axioms Rank2Cert540.indep
#print axioms Rank2Cert540.count
