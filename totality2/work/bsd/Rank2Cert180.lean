/-
  bsd/Rank2Cert180.lean — T39 cycle 539 (goal G253): rank ≥ 2 for 4 of the 6 congruent curves in 36601–36800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert180
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (36610, (false, 5915, 3, 25336675), (false, 1824774196, 977, 1490735224008492)),
   (36642, (true, 144150, 1, 52931880), (false, 9381902, 37, 150937197040)),
   (36707, (false, 18163475, 23, 29263520880), (true, 922716, 5, 92522514)),
   (36777, (true, 42025, 1, 4168880), (false, 234623, 24, 10260238015))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert180

#print axioms Rank2Cert180.on_curve
#print axioms Rank2Cert180.indep
#print axioms Rank2Cert180.count
