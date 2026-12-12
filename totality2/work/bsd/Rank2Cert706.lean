/-
  bsd/Rank2Cert706.lean — T39 cycle 1604 (goal G842): rank ≥ 2 for 3 of the 6 congruent curves in 141801–142000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert706
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (141906, (false, 561912384, 167, 92863660372560), (false, 433365392, 59, 4935334831912)),
   (141954, (false, 21248850, 13, 51334446240), (true, 342592422393, 1078, 175747227929422227)),
   (141985, (true, 73565975397721, 10010, 619068219528631152981), (true, 920694798382980625, 2429258, 366145781728135657964475375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert706

#print axioms Rank2Cert706.on_curve
#print axioms Rank2Cert706.indep
#print axioms Rank2Cert706.count
