/-
  bsd/Rank2Cert1015.lean — T39 cycle 2386 (goal G887): rank ≥ 2 for 2 of the 9 congruent curves in 203601–203800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1015
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (203658, (true, 86816496, 5, 807523637544), (false, 15572144994, 605, 9096983894073096)),
   (203721, (true, 981225, 2, 541439955), (true, 37686068641, 430, 226439123936311))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1015

#print axioms Rank2Cert1015.on_curve
#print axioms Rank2Cert1015.indep
#print axioms Rank2Cert1015.count
