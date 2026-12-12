/-
  bsd/Rank2Cert168.lean — T39 cycle 526 (goal G240): rank ≥ 2 for 3 of the 6 congruent curves in 34201–34400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert168
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (34241, (true, 1238593, 1, 1377929232), (true, 727951946401, 3344, 528231298859882865)),
   (34289, (true, 6265494591409, 12513, 8084788231890894400), (true, 19748146680222138721, 34640, 87758565660761591645569425519)),
   (34314, (true, 45486, 1, 6368040), (true, 2514726, 5, 3748618224))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert168

#print axioms Rank2Cert168.on_curve
#print axioms Rank2Cert168.indep
#print axioms Rank2Cert168.count
