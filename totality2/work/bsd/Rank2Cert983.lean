/-
  bsd/Rank2Cert983.lean — T39 cycle 2322 (goal G884): rank ≥ 2 for 2 of the 6 congruent curves in 197201–197400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert983
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (197210, (false, 160000, 1, 46116000), (false, 197136, 1, 2398488)),
   (197258, (true, 7631901, 5, 16091156601), (false, 3095518, 127, 5597685941640))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert983

#print axioms Rank2Cert983.on_curve
#print axioms Rank2Cert983.indep
#print axioms Rank2Cert983.count
