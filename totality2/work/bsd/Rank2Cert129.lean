/-
  bsd/Rank2Cert129.lean — T39 cycle 481 (goal G198): rank ≥ 2 for 4 of the 10 congruent curves in 26401–26600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert129
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (26426, (true, 93897523850, 1373, 24389492182673280), (true, 608438137, 114, 12388674875219)),
   (26441, (true, 20730977, 28, 1029460881), (true, 73954083025, 819, 19524543468090760)),
   (26474, (true, 7812126, 5, 21756530376), (true, 27342, 1, 1130136)),
   (26593, (true, 4950967, 9, 9919006300), (true, 850720299025, 387, 784649015014834180))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert129

#print axioms Rank2Cert129.on_curve
#print axioms Rank2Cert129.indep
#print axioms Rank2Cert129.count
