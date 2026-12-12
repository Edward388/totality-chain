/-
  bsd/Rank2Cert142.lean — T39 cycle 495 (goal G212): rank ≥ 2 for 3 of the 6 congruent curves in 29001–29200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert142
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (29041, (true, 1651225, 3, 2095074280), (false, 57600, 169, 199065599760)),
   (29154, (true, 33282, 1, 2928816), (false, 394304912, 873, 441137861979688)),
   (29185, (true, 28201144465, 142, 4734842338604625), (true, 192793225, 81, 311584676300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert142

#print axioms Rank2Cert142.on_curve
#print axioms Rank2Cert142.indep
#print axioms Rank2Cert142.count
