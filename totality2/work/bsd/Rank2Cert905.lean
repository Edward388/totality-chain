/-
  bsd/Rank2Cert905.lean — T39 cycle 2158 (goal G876): rank ≥ 2 for 2 of the 10 congruent curves in 181601–181800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert905
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (181649, (true, 15808004225, 61, 1985720896716180), (true, 82217905973281, 11234, 715937636030619787785)),
   (181769, (true, 236992, 1, 74030376), (true, 2028521461299975625, 1453068, 2836965577055055308660158075))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert905

#print axioms Rank2Cert905.on_curve
#print axioms Rank2Cert905.indep
#print axioms Rank2Cert905.count
