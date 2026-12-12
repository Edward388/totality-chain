/-
  bsd/Rank2Cert725.lean — T39 cycle 1642 (goal G844): rank ≥ 2 for 2 of the 9 congruent curves in 145601–145800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert725
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (145635, (false, 5357259, 11, 38856532464), (false, 12635, 13, 2766559600)),
   (145761, (false, 52983, 1, 31256316), (true, 71990457, 2, 610798767579))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert725

#print axioms Rank2Cert725.on_curve
#print axioms Rank2Cert725.indep
#print axioms Rank2Cert725.count
