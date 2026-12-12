/-
  bsd/Rank2Cert708.lean — T39 cycle 1608 (goal G843): rank ≥ 2 for 2 of the 8 congruent curves in 142201–142400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert708
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (142265, (true, 1755625, 3, 1591563500), (true, 2316248147751615289, 2045275, 3406810094159665059175171788)),
   (142370, (false, 72220414, 25, 441735787584), (false, 786324230, 287, 328098756373800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert708

#print axioms Rank2Cert708.on_curve
#print axioms Rank2Cert708.indep
#print axioms Rank2Cert708.count
