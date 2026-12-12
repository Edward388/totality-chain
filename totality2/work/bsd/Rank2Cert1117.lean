/-
  bsd/Rank2Cert1117.lean — T39 cycle 2590 (goal G898): rank ≥ 2 for 3 of the 6 congruent curves in 224001–224200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1117
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (224049, (true, 236992, 1, 37605736), (true, 12510225, 2, 44134726545)),
   (224105, (true, 931095, 1, 872031600), (false, 372814295, 44, 4284999722325)),
   (224170, (true, 86641705, 18, 439706652875), (true, 114044667025, 354, 37326747192691175))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1117

#print axioms Rank2Cert1117.on_curve
#print axioms Rank2Cert1117.indep
#print axioms Rank2Cert1117.count
