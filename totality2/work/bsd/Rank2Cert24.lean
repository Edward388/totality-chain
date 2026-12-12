/-
  bsd/Rank2Cert24.lean — T39 cycle 356 (goal G82): rank ≥ 2 for 10 of the 12 congruent curves in 5401–5600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert24
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (5465, (false, 15376, 13, 114508668), (true, 199842079369, 5251, 58680226848300372)),
   (5466, (true, 58482, 1, 14080824), (true, 29240652, 73, 13846750596)),
   (5467, (false, 5103, 4, 6237945), (true, 12476475, 19, 43514617740)),
   (5473, (true, 601947877609, 9775, 231284941301315148), (true, 1730869140625, 5117, 2269356696260362500)),
   (5474, (true, 15842, 1, 1871136), (true, 440657, 2, 292155591)),
   (5506, (false, 94864, 113, 21654263400), (false, 29506562, 137, 537985639632)),
   (5545, (false, 17424, 13, 123676476), (true, 20295025, 58, 36022948575)),
   (5546, (true, 62658, 1, 15622728), (false, 4903463, 42, 18745969411)),
   (5569, (true, 1124193841, 217, 36653234902320), (true, 19111454872225, 57288, 24418616224651698545)),
   (5593, (true, 319225, 1, 180334440), (false, 2053007, 24, 3557252105))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 10 := rfl

end Rank2Cert24

#print axioms Rank2Cert24.on_curve
#print axioms Rank2Cert24.indep
#print axioms Rank2Cert24.count
