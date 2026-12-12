/-
  bsd/Rank2Cert585.lean — T39 cycle 1354 (goal G797): rank ≥ 2 for 3 of the 11 congruent curves in 117601–117800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert585
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (117705, (true, 123120, 1, 12671100), (true, 13683705, 4, 50136374925)),
   (117730, (false, 126494480, 33, 234959568200), (true, 6532680625, 68, 526167414756375)),
   (117746, (false, 817216, 5, 2556455952), (false, 4751650, 37, 351223092480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert585

#print axioms Rank2Cert585.on_curve
#print axioms Rank2Cert585.indep
#print axioms Rank2Cert585.count
