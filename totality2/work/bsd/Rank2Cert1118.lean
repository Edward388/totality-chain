/-
  bsd/Rank2Cert1118.lean — T39 cycle 2592 (goal G898): rank ≥ 2 for 3 of the 5 congruent curves in 224201–224400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1118
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (224257, (true, 2350832, 1, 3587957340), (true, 467808121225, 399, 319031227289710340)),
   (224315, (false, 176400, 1, 58197300), (true, 2923235, 1, 4983255900)),
   (224378, (false, 336875, 27, 94938260725), (true, 326918746, 15, 5840076478544))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1118

#print axioms Rank2Cert1118.on_curve
#print axioms Rank2Cert1118.indep
#print axioms Rank2Cert1118.count
