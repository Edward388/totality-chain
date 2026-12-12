/-
  bsd/Rank2Cert1040.lean — T39 cycle 2436 (goal G890): rank ≥ 2 for 2 of the 4 congruent curves in 208601–208800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1040
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (208626, (true, 261382, 1, 80505656), (false, 715458996, 275, 421579221935508)),
   (208794, (true, 818202, 1, 715597344), (false, 480378, 7, 7083149184))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1040

#print axioms Rank2Cert1040.on_curve
#print axioms Rank2Cert1040.indep
#print axioms Rank2Cert1040.count
