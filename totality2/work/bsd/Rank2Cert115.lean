/-
  bsd/Rank2Cert115.lean — T39 cycle 466 (goal G183): rank ≥ 2 for 2 of the 7 congruent curves in 23601–23800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert115
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (23705, (true, 931225, 2, 893961525), (true, 1533895, 3, 1881271700)),
   (23730, (false, 160286, 5, 228678688), (true, 41070, 1, 6793200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert115

#print axioms Rank2Cert115.on_curve
#print axioms Rank2Cert115.indep
#print axioms Rank2Cert115.count
