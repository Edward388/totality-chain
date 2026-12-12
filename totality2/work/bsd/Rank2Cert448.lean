/-
  bsd/Rank2Cert448.lean — T39 cycle 1050 (goal G694): rank ≥ 2 for 3 of the 6 congruent curves in 90201–90400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert448
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (90321, (false, 735488, 7, 3742753456), (false, 55473, 1, 16788024)),
   (90345, (true, 1655280, 1, 2126470500), (false, 287291495, 67, 4851915557300)),
   (90370, (false, 19394606, 27, 277272405872), (true, 116667670, 9, 1257677482600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert448

#print axioms Rank2Cert448.on_curve
#print axioms Rank2Cert448.indep
#print axioms Rank2Cert448.count
