/-
  bsd/Rank2Cert31.lean — T39 cycle 370 (goal G92): rank ≥ 2 for 4 of the 8 congruent curves in 6801–7000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert31
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (6865, (true, 135295230625, 1677, 49255672411121500), (true, 119715043624969, 111159, 924290113523913473428)),
   (6882, (true, 35557, 1, 6578045), (true, 129099438, 29, 1465377928560)),
   (6923, (true, 7452, 1, 238050), (false, 145302500, 737, 45294074157150)),
   (6953, (false, 1040400, 13, 557116860), (true, 7497, 1, 242760))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert31

#print axioms Rank2Cert31.on_curve
#print axioms Rank2Cert31.indep
#print axioms Rank2Cert31.count
