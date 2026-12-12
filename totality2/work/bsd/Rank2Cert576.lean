/-
  bsd/Rank2Cert576.lean — T39 cycle 1336 (goal G786): rank ≥ 2 for 4 of the 12 congruent curves in 115801–116000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert576
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (115801, (true, 34690671, 5, 203611111656), (true, 485164017, 28, 10497664635081)),
   (115962, (true, 26236672, 9, 125481356000), (true, 24948396, 5, 123768992556)),
   (115994, (true, 5001553150, 183, 222812676702440), (true, 1260990598, 31, 44603017264848)),
   (115995, (true, 6952275, 7, 10556439300), (true, 413820, 1, 255533850))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert576

#print axioms Rank2Cert576.on_curve
#print axioms Rank2Cert576.indep
#print axioms Rank2Cert576.count
