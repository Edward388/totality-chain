/-
  bsd/Rank2Cert284.lean — T39 cycle 654 (goal G366): rank ≥ 2 for 4 of the 8 congruent curves in 57401–57600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert284
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (57491, (true, 3844243, 1, 7536464832), (true, 22602176, 17, 72849638520)),
   (57545, (false, 34969, 25, 6725568696), (true, 255904009, 33, 3969054318752)),
   (57570, (true, 255025, 2, 55340425), (true, 61206, 1, 5141304)),
   (57585, (true, 3045025, 7, 1997536400), (true, 223260, 1, 101921850))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert284

#print axioms Rank2Cert284.on_curve
#print axioms Rank2Cert284.indep
#print axioms Rank2Cert284.count
