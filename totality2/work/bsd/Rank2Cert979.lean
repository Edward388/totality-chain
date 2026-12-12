/-
  bsd/Rank2Cert979.lean — T39 cycle 2314 (goal G884): rank ≥ 2 for 3 of the 5 congruent curves in 196401–196600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert979
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (196417, (true, 782974715448202225, 39564, 692821845388277557663934665), (false, 4769897873, 213, 519859998739900)),
   (196513, (false, 30625, 1, 33969600), (true, 51890625, 1, 373792203000)),
   (196595, (true, 11906605, 1, 41079269400), (true, 13598279555, 11, 1585715543657700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert979

#print axioms Rank2Cert979.on_curve
#print axioms Rank2Cert979.indep
#print axioms Rank2Cert979.count
