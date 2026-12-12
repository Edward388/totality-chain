/-
  bsd/Rank2Cert460.lean — T39 cycle 1076 (goal G711): rank ≥ 2 for 2 of the 9 congruent curves in 92601–92800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert460
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (92690, (true, 894010, 3, 303963400), (true, 24011546, 11, 104036606856)),
   (92786, (false, 850, 1, 2705040), (true, 10957933816729, 5020, 35438355457156383933))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert460

#print axioms Rank2Cert460.on_curve
#print axioms Rank2Cert460.indep
#print axioms Rank2Cert460.count
