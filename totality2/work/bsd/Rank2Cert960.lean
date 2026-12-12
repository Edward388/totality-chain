/-
  bsd/Rank2Cert960.lean — T39 cycle 2276 (goal G882): rank ≥ 2 for 3 of the 12 congruent curves in 192601–192800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert960
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (192634, (false, 6578234, 7, 17361829680), (true, 103014302, 23, 153136633896)),
   (192665, (false, 4084839, 10, 38054236341), (true, 45371130025, 102, 9654841318712525)),
   (192729, (false, 242820219408, 2297, 486589340620381284), (true, 15975545615304025, 102399, 2002998978226648239114160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert960

#print axioms Rank2Cert960.on_curve
#print axioms Rank2Cert960.indep
#print axioms Rank2Cert960.count
