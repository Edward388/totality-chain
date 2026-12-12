/-
  bsd/Rank2Cert357.lean — T39 cycle 816 (goal G527): rank ≥ 2 for 2 of the 8 congruent curves in 72001–72200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert357
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (72001, (false, 8388161, 17, 55152021960), (true, 7775888761, 280, 471581186797491)),
   (72041, (false, 1800964, 5, 19892466), (true, 830824417200625, 71682, 21439420960866920028575))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert357

#print axioms Rank2Cert357.on_curve
#print axioms Rank2Cert357.indep
#print axioms Rank2Cert357.count
