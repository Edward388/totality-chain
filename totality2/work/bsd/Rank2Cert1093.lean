/-
  bsd/Rank2Cert1093.lean — T39 cycle 2542 (goal G895): rank ≥ 2 for 4 of the 9 congruent curves in 219201–219400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1093
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (219219, (false, 213444, 5, 2530058454), (true, 14054469, 7, 33977649420)),
   (219282, (true, 277725, 1, 89816265), (false, 146718150, 803, 1712678167213560)),
   (219355, (false, 218405, 1, 9530400), (true, 1566264765025, 902, 1947421585739311575)),
   (219385, (false, 127449, 1, 63748776), (true, 94507581693001, 19767, 386856095597172296576))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert1093

#print axioms Rank2Cert1093.on_curve
#print axioms Rank2Cert1093.indep
#print axioms Rank2Cert1093.count
