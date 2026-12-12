/-
  bsd/Rank2Cert329.lean — T39 cycle 727 (goal G440): rank ≥ 2 for 2 of the 3 congruent curves in 66401–66600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert329
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (66409, (false, 3132927, 8, 5083579137), (true, 3380375881, 75, 195334733706596)),
   (66489, (true, 138493479, 17, 1614072684960), (true, 99775055625, 1171, 12802157423703900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert329

#print axioms Rank2Cert329.on_curve
#print axioms Rank2Cert329.indep
#print axioms Rank2Cert329.count
