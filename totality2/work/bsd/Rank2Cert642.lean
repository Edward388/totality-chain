/-
  bsd/Rank2Cert642.lean — T39 cycle 1476 (goal G835): rank ≥ 2 for 3 of the 5 congruent curves in 129001–129200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert642
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (129010, (true, 159790, 1, 37688400), (true, 202726314, 25, 2648326465512)),
   (129090, (false, 123210, 1, 13519800), (false, 266240, 3, 583523200)),
   (129129, (false, 8578479, 32, 386467520985), (true, 764841, 2, 493322445))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert642

#print axioms Rank2Cert642.on_curve
#print axioms Rank2Cert642.indep
#print axioms Rank2Cert642.count
