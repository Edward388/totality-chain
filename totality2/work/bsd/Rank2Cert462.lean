/-
  bsd/Rank2Cert462.lean — T39 cycle 1080 (goal G713): rank ≥ 2 for 5 of the 11 congruent curves in 93001–93200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert462
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (93010, (false, 36748890, 47, 1225425763800), (false, 3343319, 6, 335826379)),
   (93035, (true, 3592951893090169, 175744, 129290434913494005496653), (false, 1191625515, 977, 3065252702421000)),
   (93041, (false, 38025, 1, 16558620), (false, 41616, 1, 16975860)),
   (93171, (false, 492804, 5, 1598135994), (true, 8956666287361, 1822, 26789245679172401945)),
   (93193, (false, 389376, 5, 1433363568), (true, 631667689, 80, 5227973412363))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert462

#print axioms Rank2Cert462.on_curve
#print axioms Rank2Cert462.indep
#print axioms Rank2Cert462.count
