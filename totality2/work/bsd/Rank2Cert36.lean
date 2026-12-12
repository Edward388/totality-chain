/-
  bsd/Rank2Cert36.lean — T39 cycle 376 (goal G97): rank ≥ 2 for 3 of the 4 congruent curves in 7801–8000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert36
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (7874, (true, 7753922, 1, 21591455424), (true, 11093598, 1, 36949496688)),
   (7881, (true, 3845521, 22, 957389615), (true, 13620924, 23, 47857489650)),
   (7995, (true, 42025, 2, 5589325), (true, 15600, 1, 1673100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert36

#print axioms Rank2Cert36.on_curve
#print axioms Rank2Cert36.indep
#print axioms Rank2Cert36.count
