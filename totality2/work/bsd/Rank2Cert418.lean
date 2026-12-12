/-
  bsd/Rank2Cert418.lean — T39 cycle 984 (goal G647): rank ≥ 2 for 2 of the 6 congruent curves in 84201–84400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert418
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (84315, (true, 11015235, 1, 36557621100), (true, 138765, 1, 41055300)),
   (84354, (false, 14323314162, 1781, 31976588071993248), (true, 486706088793, 2014, 241481166904716093))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert418

#print axioms Rank2Cert418.on_curve
#print axioms Rank2Cert418.indep
#print axioms Rank2Cert418.count
