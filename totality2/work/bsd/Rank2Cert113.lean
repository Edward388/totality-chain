/-
  bsd/Rank2Cert113.lean — T39 cycle 464 (goal G181): rank ≥ 2 for 3 of the 8 congruent curves in 23201–23400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert113
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (23218, (true, 70356650, 23, 581081602920), (false, 765123246, 545, 189580659910992)),
   (23329, (false, 1089329, 7, 361683960), (false, 1212944, 15, 5624484796)),
   (23385, (true, 4406460, 11, 7090782750), (true, 14263937985, 778, 210558462946425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert113

#print axioms Rank2Cert113.on_curve
#print axioms Rank2Cert113.indep
#print axioms Rank2Cert113.count
