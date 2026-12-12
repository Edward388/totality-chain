/-
  bsd/Rank2Cert488.lean — T39 cycle 1138 (goal G753): rank ≥ 2 for 5 of the 12 congruent curves in 98201–98400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert488
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (98209, (true, 60827610121, 734, 7400855518823325), (true, 80791535641, 74, 22963557662500875)),
   (98210, (false, 3486014, 9, 13350637216), (true, 4279150, 3, 8660999600)),
   (98258, (true, 802857650, 89, 5583238489920), (true, 2505250804703405055025, 2806986, 125394011075111896384086500580745)),
   (98274, (true, 3583074, 1, 6779852640), (true, 146329986, 31, 1352089070640)),
   (98345, (true, 1338649, 3, 1161947332), (false, 3136, 5, 137682888))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert488

#print axioms Rank2Cert488.on_curve
#print axioms Rank2Cert488.indep
#print axioms Rank2Cert488.count
