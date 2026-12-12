/-
  bsd/Rank2Cert613.lean — T39 cycle 1410 (goal G820): rank ≥ 2 for 3 of the 7 congruent curves in 123201–123400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert613
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (123234, (true, 133215954, 13, 1518661875600), (true, 36885882, 17, 58306519656)),
   (123281, (true, 116737472, 23, 1046117596776), (true, 354189395025, 326, 210647348732534415)),
   (123321, (false, 8448, 1, 11308176), (true, 1111355569, 42, 36332563309055))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert613

#print axioms Rank2Cert613.on_curve
#print axioms Rank2Cert613.indep
#print axioms Rank2Cert613.count
