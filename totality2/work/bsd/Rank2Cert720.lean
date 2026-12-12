/-
  bsd/Rank2Cert720.lean — T39 cycle 1632 (goal G844): rank ≥ 2 for 2 of the 7 congruent curves in 144601–144800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert720
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (144690, (true, 1376410, 3, 523035800), (true, 1022476, 1, 1023498476)),
   (144705, (false, 28274895, 14, 11822810175), (true, 1350302100625, 1927, 1439497330073189000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert720

#print axioms Rank2Cert720.on_curve
#print axioms Rank2Cert720.indep
#print axioms Rank2Cert720.count
