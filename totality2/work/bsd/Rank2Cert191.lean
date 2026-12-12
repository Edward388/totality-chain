/-
  bsd/Rank2Cert191.lean — T39 cycle 551 (goal G265): rank ≥ 2 for 6 of the 8 congruent curves in 38801–39000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert191
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (38801, (true, 1423249, 1, 1697304960), (true, 14977025, 16, 43379700735)),
   (38883, (true, 43936584627, 341, 9160678696419900), (true, 5411601901225, 10574, 7496553839226078835)),
   (38890, (false, 285610, 7, 1006902000), (true, 20705195449, 240, 2961845192586707)),
   (38922, (false, 15332148, 29, 113242313340), (true, 520147056, 115, 1705501522296)),
   (38985, (true, 319225, 2, 157377925), (true, 2293215, 1, 3472197300)),
   (38995, (false, 1628176, 113, 635351653068), (true, 11127085225, 422, 917098107379725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert191

#print axioms Rank2Cert191.on_curve
#print axioms Rank2Cert191.indep
#print axioms Rank2Cert191.count
