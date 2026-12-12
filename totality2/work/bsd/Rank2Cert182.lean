/-
  bsd/Rank2Cert182.lean — T39 cycle 542 (goal G256): rank ≥ 2 for 4 of the 6 congruent curves in 37001–37200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert182
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (37009, (false, 17, 1, 152592), (false, 278528, 9, 1575230336)),
   (37065, (true, 3115225, 2, 5492141675), (true, 11068215, 17, 9269469000)),
   (37122, (false, 79350, 11, 1265092920), (true, 14937258, 19, 25500487320)),
   (37185, (true, 42025, 1, 4013900), (true, 7474185, 13, 11061793800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert182

#print axioms Rank2Cert182.on_curve
#print axioms Rank2Cert182.indep
#print axioms Rank2Cert182.count
