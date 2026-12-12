/-
  bsd/Rank2Cert273.lean — T39 cycle 643 (goal G355): rank ≥ 2 for 2 of the 5 congruent curves in 55201–55400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert273
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (55290, (true, 56454, 1, 2709792), (true, 3230956365, 59, 183326282582625)),
   (55361, (true, 696348, 1, 579245478), (true, 422754721, 10, 8691514482231))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert273

#print axioms Rank2Cert273.on_curve
#print axioms Rank2Cert273.indep
#print axioms Rank2Cert273.count
