/-
  bsd/Rank2Cert411.lean — T39 cycle 970 (goal G636): rank ≥ 2 for 2 of the 2 congruent curves in 82801–83000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert411
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (82915, (false, 17792915, 39, 526647325400), (false, 254035, 7, 2043738600)),
   (82945, (false, 576, 1, 1990632), (true, 58665422545, 528, 13058941544054425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert411

#print axioms Rank2Cert411.on_curve
#print axioms Rank2Cert411.indep
#print axioms Rank2Cert411.count
