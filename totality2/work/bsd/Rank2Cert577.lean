/-
  bsd/Rank2Cert577.lean — T39 cycle 1338 (goal G797): rank ≥ 2 for 4 of the 8 congruent curves in 116001–116200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert577
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (116049, (true, 146652, 1, 34336566), (true, 143840463, 1, 1725128568072)),
   (116090, (false, 2840890, 7, 8306485200), (true, 281007454, 25, 4550875573608)),
   (116153, (true, 452025, 1, 293704320), (true, 9936144187225, 2111, 31277838446646221640)),
   (116186, (true, 1184908, 1, 1283597988), (true, 6406828, 7, 7438327308))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert577

#print axioms Rank2Cert577.on_curve
#print axioms Rank2Cert577.indep
#print axioms Rank2Cert577.count
