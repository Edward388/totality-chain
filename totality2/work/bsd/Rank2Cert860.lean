/-
  bsd/Rank2Cert860.lean — T39 cycle 2060 (goal G872): rank ≥ 2 for 2 of the 7 congruent curves in 172601–172800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert860
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (172601, (true, 1221025, 2, 1112842185), (true, 10369337, 2, 33316679781)),
   (172777, (true, 286754337, 16, 4797733974705), (true, 2808981450030625, 71008, 141534820346682355803825))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert860

#print axioms Rank2Cert860.on_curve
#print axioms Rank2Cert860.indep
#print axioms Rank2Cert860.count
