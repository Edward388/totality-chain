/-
  bsd/Rank2Cert51.lean — T39 cycle 392 (goal G112): rank ≥ 2 for 3 of the 3 congruent curves in 10801–11000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert51
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (10810, (false, 68890, 7, 137846400), (true, 101614, 3, 9348488)),
   (10945, (false, 14137695, 43, 54445462500), (true, 428697025, 58, 8843374354425)),
   (10961, (false, 150544, 73, 22663458300), (true, 1238593, 9, 961148168))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert51

#print axioms Rank2Cert51.on_curve
#print axioms Rank2Cert51.indep
#print axioms Rank2Cert51.count
