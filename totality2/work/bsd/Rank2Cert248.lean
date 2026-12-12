/-
  bsd/Rank2Cert248.lean — T39 cycle 616 (goal G329): rank ≥ 2 for 2 of the 9 congruent curves in 50201–50400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert248
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (50235, (false, 41616, 13, 1731881052), (true, 109589109315, 689, 35409265139587500)),
   (50266, (true, 61525625, 2, 482593793325), (true, 25553676154, 513, 3494941523114320))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert248

#print axioms Rank2Cert248.on_curve
#print axioms Rank2Cert248.indep
#print axioms Rank2Cert248.count
