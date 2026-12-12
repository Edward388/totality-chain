/-
  bsd/Rank2Cert995.lean — T39 cycle 2346 (goal G885): rank ≥ 2 for 3 of the 7 congruent curves in 199601–199800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert995
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (199641, (false, 24032775, 11, 11973281580), (false, 69715191, 199, 66008933303040)),
   (199745, (true, 721838680745, 1172, 567253891440074475), (true, 3805467120, 131, 101955997443300)),
   (199795, (true, 11993404, 3, 41065473142), (true, 83377600, 11, 728626932600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert995

#print axioms Rank2Cert995.on_curve
#print axioms Rank2Cert995.indep
#print axioms Rank2Cert995.count
