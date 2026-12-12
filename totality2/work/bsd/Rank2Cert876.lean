/-
  bsd/Rank2Cert876.lean — T39 cycle 2092 (goal G873): rank ≥ 2 for 4 of the 15 congruent curves in 175801–176000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert876
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (175827, (true, 222163548, 1, 3311380354050), (false, 271222500, 121, 42159481758450)),
   (175849, (true, 11215801, 7, 24044882280), (false, 39428879936, 1155, 45918567076344488)),
   (175890, (false, 156816, 1, 31546152), (true, 206310, 1, 48976200)),
   (175921, (false, 6125087, 98, 4181413464663), (true, 20732185734121, 3818, 93674120691588585645))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert876

#print axioms Rank2Cert876.on_curve
#print axioms Rank2Cert876.indep
#print axioms Rank2Cert876.count
