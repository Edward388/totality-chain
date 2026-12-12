/-
  bsd/Rank2Cert951.lean — T39 cycle 2258 (goal G881): rank ≥ 2 for 3 of the 10 congruent curves in 190801–191000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert951
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (190883, (false, 2428447, 4, 2886244305), (true, 2702440225, 66, 133671354801335)),
   (190978, (true, 347778, 1, 171403680), (false, 94178, 1, 50986320)),
   (190995, (true, 69483981, 5, 577828785996), (true, 626949120, 1, 15698148228000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert951

#print axioms Rank2Cert951.on_curve
#print axioms Rank2Cert951.indep
#print axioms Rank2Cert951.count
