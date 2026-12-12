/-
  bsd/Rank2Cert1191.lean — T39 cycle 2750 (goal G905): rank ≥ 2 for 2 of the 5 congruent curves in 238801–239000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1191
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (238810, (true, 33745690, 9, 160629484400), (false, 391534, 7, 7317960936)),
   (238931, (false, 537103, 368, 23713569268809), (false, 594549648, 53, 7592702040924))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1191

#print axioms Rank2Cert1191.on_curve
#print axioms Rank2Cert1191.indep
#print axioms Rank2Cert1191.count
