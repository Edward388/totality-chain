/-
  bsd/Rank2Cert240.lean — T39 cycle 607 (goal G320): rank ≥ 2 for 2 of the 12 congruent curves in 48601–48800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert240
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (48691, (false, 2116, 1, 2237670), (true, 17730332, 19, 9782963106)),
   (48705, (true, 3480975, 7, 4727937600), (false, 1797119, 36, 84584518271))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert240

#print axioms Rank2Cert240.on_curve
#print axioms Rank2Cert240.indep
#print axioms Rank2Cert240.count
